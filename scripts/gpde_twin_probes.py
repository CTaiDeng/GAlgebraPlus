"""Total-energy Poisson spectra and threshold witnesses using identical exterior probe rows."""

import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

from gpde_energy_graph import calibration, members
from gpde_energy_radius import linear
from gpde_observation_radius import rational


def probe_graph(spec):
    n = spec["modes"]
    if type(n) is not int or n < 1:
        raise ValueError("expected a positive mode count")
    graph = [0] * n
    for i, j in spec["edges"]:
        if type(i) is not int or type(j) is not int or not (0 <= i < n and 0 <= j < n) or i == j:
            raise ValueError("invalid pair of original modes")
        graph[i] |= 1 << j
        graph[j] |= 1 << i
    return graph


def twin_classes(graph):
    open_rows, closed_rows = {}, {}
    for i, row in enumerate(graph):
        open_rows.setdefault(row, []).append(i)
        closed_rows.setdefault(row | (1 << i), []).append(i)
    classes, within = [], []
    for i, row in enumerate(graph):
        group = open_rows[row]
        joined = len(group) == 1
        if joined:
            group = closed_rows[row | (1 << i)]
        if group[0] == i:
            classes.append(group)
            within.append(int(joined))
    reps = [group[0] for group in classes]
    quotient = [sum(1 << j for j,v in enumerate(reps) if (graph[u] >> v) & 1) for u in reps]
    return classes, within, quotient


def occupancy_mass(counts, active, within, quotient, diagonal):
    matrix = [
        [within[i] + Q(diagonal - within[i], counts[i]) if i == j
         else (quotient[i] >> j) & 1 for j in active] for i in active
    ]
    vector = linear(matrix, [1] * len(matrix))
    if vector is None or min(vector) <= 0:
        raise ArithmeticError("the original probe classes lost an active contact")
    return 1 / sum(vector)


def weighted_clique(classes, within, quotient, budget):
    k = len(classes)
    weights = [len(g) if joined else 1 for g,joined in zip(classes, within)]
    full = (1 << k) - 1
    universal = sum(1 << j for j in range(k) if quotient[j] == (full ^ (1 << j)))
    baseline = sum(weights[j] for j in members(universal))
    tasks = [(full ^ universal, universal, baseline)]
    best, size, visits = universal, baseline, 0
    while tasks:
        if visits >= budget:
            return None, visits
        rest, chosen, weight = tasks.pop()
        visits += 1
        if weight > size:
            size, best = weight, chosen
        if not rest or weight + sum(weights[j] for j in members(rest)) <= size:
            continue
        bit = rest & -rest
        j = bit.bit_length()-1
        rest ^= bit
        tasks.extend(((rest, chosen, weight), (rest & quotient[j], chosen | bit, weight + weights[j])))
    modes = [v for j in members(best) for v in classes[j][:weights[j]]]
    return modes, visits


def solve(spec):
    graph = probe_graph(spec)
    n = len(graph)
    classes, within, quotient = twin_classes(graph)
    k = len(classes)
    out = dict(classes=classes, within_edges=within, quotient_order=k)
    cap = spec.get("selection_budget", (n+1)**2)
    if type(cap) is not int or cap < 0:
        raise ValueError("selection budget must be a nonnegative integer")
    if "critical_order" in spec:
        r = spec["critical_order"]
        if type(r) is not int:
            raise ValueError("critical order must be an integer")
        good, bad, _ = calibration(n, r)
        word, visits = weighted_clique(classes, within, quotient, cap)
        out.update(clique_states=visits, critical_order=r)
        if word is None:
            return dict(out, computed=False)
        size = len(word)
        out.update(computed=True, maximum_clique=word, reaches_lower_endpoint=size >= r,
                   lower_endpoint=str(good), missing_pair_endpoint=str(bad))
        if size >= r:
            out.update(critical_energy_squared=str(good), critical_contact=word[:r])
        elif size == r - 1:
            mask = sum(1 << v for v in word)
            for j in range(n):
                if mask >> j & 1 or (mask & ~graph[j]).bit_count() != 1:
                    continue
                out.update(critical_energy_squared=str(bad), critical_contact=[*word,j])
                break
        return out
    b = rational(spec["noise_squared"]) if "noise_squared" in spec else None
    if b is not None and b < 0:
        raise ValueError("negative total energy")
    total = prod(len(group)+1 for group in classes) - 1
    out.update(number_of_selections=total)
    if total > cap:
        return dict(out, computed=False)
    best = {}
    for counts in product(*(range(len(group)+1) for group in classes)):
        size = sum(counts)
        if size:
            active = [i for i in range(k) if counts[i]]
            mu = occupancy_mass(counts, active, within, quotient, n+1)
            if size not in best or mu > best[size][0]:
                best[size] = mu, counts
    energies = [n + 1 - best[i][0] for i in range(1,n+1)]
    out.update(computed=True, minimum_energy_by_size=list(map(str, energies)))
    if b is not None:
        r = max(i for i,e in enumerate(energies,1) if e <= b)
        counts = best[r][1]
        out.update(worst_squared=str(1-Q(1,r)), witness_modes=[
            v for group, take in zip(classes,counts) for v in group[:take]])
    return out


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    result = solve(json.loads(parser.parse_args().source.read_text(encoding="utf8"), parse_float=Decimal))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

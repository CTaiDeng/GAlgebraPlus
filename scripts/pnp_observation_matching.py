"""Perfect matching for three-state sites with signed observations used at most twice."""
from collections import defaultdict, deque
from itertools import combinations


def maximum_matching(graph):
    """Edmonds' alternating forest and odd-cycle contractions, as in SatParityMatching.lean."""
    n = len(graph)
    mate = [-1]*n
    def augment(root):
        base = list(range(n))
        parent = [-1]*n
        outer = {root}
        queue = deque([root])
        def common(v,w):
            path = set()
            while True:
                v = base[v]
                path.add(v)
                if mate[v]<0:
                    break
                v = parent[mate[v]]
            while base[w] not in path:
                w = parent[mate[base[w]]]
            return base[w]
        def trace(v,ancestor,child,marked):
            while base[v] != ancestor:
                marked.update((base[v],base[mate[v]]))
                parent[v] = child
                child = mate[v]
                v = parent[child]
        while queue:
            v = queue.popleft()
            for w in graph[v]:
                if base[v]==base[w] or mate[v]==w:
                    continue
                if w==root or (mate[w]>=0 and parent[mate[w]]>=0):
                    ancestor = common(v,w)
                    marked = set()
                    trace(v,ancestor,w,marked)
                    trace(w,ancestor,v,marked)
                    for i in range(n):
                        if base[i] in marked:
                            base[i]=ancestor
                            if i not in outer:
                                outer.add(i)
                                queue.append(i)
                elif parent[w]<0:
                    parent[w] = v
                    if mate[w]<0:
                        tip = w
                        while tip>=0:
                            prev = parent[tip]
                            nxt = mate[prev]
                            mate[tip],mate[prev] = prev,tip
                            tip = nxt
                        return
                    if mate[w] not in outer:
                        outer.add(mate[w])
                        queue.append(mate[w])
    for i in range(n):
        if mate[i]<0:
            augment(i)
    return mate


def matching_quotas(sites, pins, quotas):
    # A matched site-to-port edge means this occurrence is true.
    if len(quotas) != len(sites) or any(q < 0 for q in quotas):
        raise ValueError("invalid site quotas")
    if any(q > len(row) for row,q in zip(sites,quotas)):
        return None
    graph = []
    def vertex():
        graph.append([])
        return len(graph)-1
    def edge(a,b):
        graph[a].append(b)
        graph[b].append(a)
    slots = [tuple(vertex() for _ in range(q)) for q in quotas]
    ports = defaultdict(list)
    positions = []
    for i,row in enumerate(sites):
        local = {}
        for j,(name,negated) in enumerate(row):
            if name is None or name in pins:
                bit = (0 if name is None else pins[name]) ^ negated
                if not bit:
                    continue
                p = vertex()
            else:
                p = vertex()
                ports[name].append((p,negated))
            local[p] = j
            for slot in slots[i]:
                edge(slot,p)
        positions.append(local)
    optional = []
    for uses in ports.values():
        if len(uses)==1:
            optional.append(uses[0][0])
        else:
            (a,s),(b,t) = uses
            if s==t:
                edge(a,b)
            else:
                center = vertex()
                edge(center,a)
                edge(center,b)
    if len(graph)%2:
        optional.append(vertex())
    for a,b in combinations(optional,2):
        edge(a,b)
    mate = maximum_matching(graph)
    if any(j<0 for j in mate):
        return None
    return [tuple(local[mate[s]] for s in row_slots) for local,row_slots in zip(positions,slots)]


def matching_sites(sites, pins):
    selected = matching_quotas(sites,pins,[1]*len(sites))
    return None if selected is None else [row[0] for row in selected]


def exact_one(sites, cap):
    uses = defaultdict(int)
    for row in sites:
        for name,_ in row:
            if name is not None:
                uses[name] += 1
    heavy = [v for v,k in uses.items() if k>2]
    if 1 << len(heavy) > cap:
        return None,None
    for word in range(1 << len(heavy)):
        pins = {v:(word >> i)&1 for i,v in enumerate(heavy)}
        colors = matching_sites(sites,pins)
        if colors is not None:
            return True,colors
    return False,None

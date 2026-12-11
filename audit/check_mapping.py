from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import tomllib

HERE = Path(__file__).resolve().parents[1] / "GAlgebraPlus"
READBACK_PRINCIPLE = "法空间内蕴回读不构成经典原题的附加条件。"
LAYER_PRINCIPLE = (
    "母空间内蕴证明、充分回读或双向等价、原命题在回读处证毕、原空间交叉验证与工程兑现"
    "是彼此独立的登记层级，不得相互替代，也不得因某一层级缺失而否定另一层级已闭合的结论。"
)
LAYER_KEYS = (
    "registered_statement", "original_statement", "intrinsic_status", "readback_status",
    "original_status", "open_logical_obligations", "given_premises", "discharged_premises",
    "formalization_scope", "textual_proof_scope", "cross_validation_status",
    "implementation_status", "evidence_refs",
)
PARTS = HERE / "parts"
MANUSCRIPT = HERE.parent / "GAlgebraPlus_lawspace_proofs.tex"
LEAN = HERE / "lean"
TEX_MAP = PARTS / "mapping.texinc"
LEAN_AUDIT = LEAN / "Audit.lean"
FINITE_ZETA_PARTS = {
    "arithmetic_enclosures.texinc",
    "zeta_window.texinc",
}
FINITE_ZETA_MODULE = "GAlgebra.ZetaWindow"
RESEARCH_PARTS = {
    "数论族（含算术几何）": "research_arithmetic.texinc",
    "动力学/PDE 族（含变分与统计力学）": "research_dynamics.texinc",
    "代数、几何与函数论族": "research_geometry.texinc",
    "物理基础与量子理论族": "research_physics.texinc",
    "数理逻辑、可计算性与算法信息族": "research_logic.texinc",
    "生命与复杂系统族": "research_life.texinc",
    "信息、语义与认知族": "research_information.texinc",
    "社会选择与约束治理族": "research_governance.texinc",
}
TEX_LABEL = re.compile(r"\\label\{((?!sec:)[^{}]+)\}")
TEX_REFERENCE = re.compile(r"\\(?:auto|eq)?ref\{([^{}]+)\}")
TEX_CITE = re.compile(r"\\cite(?:\[[^]]*\])?\{([^{}]+)\}")
TEX_HREF = re.compile(r"\\href(?:\[[^]]*\])?\s*\{(https?://[^{}\s]+)\}\s*\{")
TEX_GROUP_TOKEN = re.compile(r"\\.|[{}]")
TEX_LEAN = re.compile(r"\\lean\{([^{}]+)\}")
PROOF_BLOCK = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition|example)\}.*?\\end\{\1\}"
    r"(?:\s*\\begin\{proof\}.*?\\end\{proof\})?",
    re.S,
)
DECLARATION = re.compile(
    r"^(?:@\[[^\]]+\]\s*)?(?:noncomputable\s+)?"
    r"(class|structure|inductive|def|theorem)\s+([^\s(:]+)"
)


def read_json(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def read_lean_declarations(package: Path = HERE) -> dict[str, tuple[str, str, int]]:
    declarations = {}
    for path in sorted((package / "lean/GAlgebra").glob("*.lean")):
        stack = []
        source = path.read_text(encoding="utf-8")
        for line_no, line in enumerate(source.splitlines(), 1):
            if line.startswith(("namespace ", "section ")):
                kind, name = line.split(maxsplit=1)
                stack.append((kind, name))
            elif line == "end" or line.startswith("end "):
                stack.pop()
            elif match := DECLARATION.match(line):
                kind, name = match.groups()
                prefix = [name for kind, name in stack if kind == "namespace"]
                qualified = ".".join([*prefix, name])
                if qualified in declarations:
                    raise ValueError(f"Repeated declaration {qualified}")
                declarations[qualified] = (kind, path.name, line_no)
        if stack:
            raise ValueError(f"Unclosed namespace or section in {path.name}")
        if re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", source):
            raise ValueError(f"Unexpected unfinished proof or added axiom in {path.name}")
        for module in re.findall(r"^import (\S+)", source, re.M):
            if module != "Init" and not module.startswith("GAlgebra."):
                raise ValueError(f"Unexpected proof import {module}")
    lakefile = (package / "lakefile.toml").read_text(encoding="utf-8")
    if re.search(r"^\s*(?:\[\[?\s*require\b|require\s*=)", lakefile, re.M):
        raise ValueError("Unexpected Lake dependency")
    manifest = package / "lake-manifest.json"
    if manifest.exists() and read_json(manifest)["packages"]:
        raise ValueError("Unexpected package in the Lake manifest")
    return declarations


def verify_public_sources(source_map: dict, labels: set[str]) -> None:
    references = source_map["references"]
    expected = (
        (2025, "v1.0", "17651584"),
        (2025, "v1.2", "17686133"),
        (2025, "v1.1", "17744672"),
        (2025, "v1.0", "17762295"),
        (2026, "v5.2", "22739417"),
        (2026, "v1.1", "24175031"),
    )
    provided = tuple((item["year"], item["version"], item["doi"].removeprefix("10.5281/zenodo."))
                     for item in references)
    keys = {item["key"] for item in references}
    if provided != expected or len(keys) != len(expected):
        raise ValueError("Public references must use the six requested releases in order")
    for item in references:
        if (item["author"] != "Gao, Z." or not item["title"] or not item["scope"]
                or not item["locator"] or not item["labels"] or not set(item["labels"]) <= labels):
            raise ValueError(f"Incomplete public reference {item}")
    manuscript = "\n".join(path.read_text(encoding="utf-8")
                           for path in [MANUSCRIPT, *PARTS.glob("*.texinc")] if path != TEX_MAP)
    used = {key.strip() for cite in TEX_CITE.findall(manuscript)
            for key in cite.split(",")}
    if used != keys:
        raise ValueError(f"Unmatched public citation keys: {sorted(used ^ keys)}")


def manuscript_locations(mapping: list[dict], package: Path = HERE) -> dict[str, tuple[str, int]]:
    actual = {}
    for path in sorted((package / "parts").glob("*.texinc")):
        if path.name == TEX_MAP.name:
            continue
        source = path.read_text(encoding="utf-8")
        for match in TEX_LABEL.finditer(source):
            label = match[1]
            if label in actual:
                raise ValueError(f"Repeated TeX label {label}")
            actual[label] = (path.relative_to(package).as_posix(), source.count("\n", 0, match.start()) + 1)
    mapped = {item["label"] for item in mapping}
    if len(mapped) != len(mapping) or mapped != actual.keys():
        raise ValueError(f"Unmatched manuscript labels: {actual.keys() ^ mapped}")
    return actual


def research_families(mapping: list[dict], package: Path = HERE) -> list[tuple[str, dict[int, str]]]:
    tex = (package / "parts/research_families.texinc").read_text(encoding="utf-8")
    rows = re.findall(r"^([^&\n]+) & (\d+) & (\\FOSsubject\{[^\n]+)\\\\$", tex, re.M)
    atom = re.compile(r"\\FOSsubject\{(\d+)\}\{([^{}\n]+)\}")
    families = []
    for name, size, cells in rows:
        subjects = {int(i): title for i, title in atom.findall(cells)}
        if len(subjects) != int(size) or atom.sub("", cells) != "、" * (int(size) - 1):
            raise ValueError(f"Invalid subject names, separators or count in {name}")
        families.append((name, subjects))
    lean = (package / "lean/GAlgebra/ResearchFamilies.lean").read_text(encoding="utf-8")
    indices = [json.loads(ids) for ids in re.findall(r"^  \| \.\w+ => (\[[\d, ]+\])$", lean, re.M)]
    if (len({name for name, _ in families}) != 8 or [list(ids) for _, ids in families] != indices
            or sorted(i for ids in indices for i in ids) != list(range(1, 45))):
        raise ValueError("The eight manuscript families must partition the 44 Lean indices exactly")
    wanted = [n for family, ids in families if family in RESEARCH_PARTS for n in ids]
    registered = [row for row in mapping if "mother" in row]
    if sorted(wanted) != list(range(1, 45)) or sorted(r["mother"] for r in registered) != sorted(wanted):
        raise ValueError("Each of the 44 subjects in the eight research families needs one acceptance entry")
    for outcome, ending in [("原题结论", "获得肯定答案"), ("反例", "由反例回答")]:
        printed = re.search(r"编号\s*\\\(([\d,]+)\\\)\s*" + ending, tex)
        expected = sorted(r["mother"] for r in registered if r["acceptance"] == outcome)
        if printed is None or list(map(int, printed[1].split(","))) != expected:
            raise ValueError(f"The manuscript summary differs from the subject-level outcomes: {outcome}")
    if any(row["supplements"] not in wanted or not row.get("supplement")
           for row in mapping if "supplements" in row):
        raise ValueError("Supplementary theorems must refer to a registered subject")
    schedules = {"inverse": "A", "drift": "B", "joint": "AB", "feedback": "C"}
    groups = {schedules[s]: json.loads(ids) for ids, s in
              re.findall(r"if n ∈ (\[[\d, ]+\]) then some \.(inverse|drift|joint|feedback)", lean)}
    keyed = lean.split("def eventSchedule ", 1)[1].split("else outstandingSchedule subject", 1)[0]
    keys = {int(k): schedules[s] for k, s in re.findall(r"\| (\d+) => some \.(\w+)", keyed)}
    if "if subject = 43 then" not in keyed or keys != {0: "B", 1: "AB", 2: "C"}:
        raise ValueError("Subject 43 requires three distinct source event keys")
    for profile in keys.values():
        groups[profile] = sorted([*groups[profile], 43])
    printed = {s: [int(n) for n in ids.split(",")] for s, ids in
               re.findall(r"^[ \t]*(A|B|AB|C)&([\d,]+)&[01]+&[01]+&[01]+(?:\\\\)?$", tex, re.M)}
    intrinsic = {r["mother"]: r["intrinsic_readback"] for r in registered if "intrinsic_readback" in r}
    labels = {r["label"]: r for r in mapping}
    if (len(intrinsic) != 33 or groups != printed or set(groups) != set(schedules.values())
            or {n for ids in groups.values() for n in ids} != set(intrinsic)
            or sum(map(len, groups.values())) != 35):
        raise ValueError("TeX, Lean and the index must cover the same 33 subjects and 35 event registrations")
    collection = read_json(package / "sources.json")["collections"][0]["locations"]
    for n, result in intrinsic.items():
        profile = result["type"]
        if n == 43:
            if profile != "B、AB、C" or result.get("events") != [{"key": k, "type": s} for k, s in keys.items()]:
                raise ValueError("Missing or misassigned governance event snapshot")
            anchor = "FOS-43 事件条件唯一分型命题"
        else:
            if n not in groups.get(profile, []):
                raise ValueError(f"Wrong event profile for {n}")
            anchor = f"FOS-{n:02} 唯一 {profile} 型命题"
        if (not result["premise"] or not result["conclusion"] or not result["labels"]
                or result["kind"] not in {"双向等价", "精确读数", "沿用既有回读", "相对独立性", "相容性界限",
                                          "不可判定性", "不可证性", "描述长度界", "不可能性"}):
            raise ValueError(f"Incomplete or mismatched native readback for {n}")
        for name in result["labels"]:
            if name not in labels or (n != 8 and n not in (labels[name].get("mother"), labels[name].get("supplements"))):
                raise ValueError(f"Missing original-domain readback for {n}: {name}")
        if not any([r["first"], r["last"]] == result["source"]
                   and r["anchor"] == anchor
                   and {"prop:research-event-readback", *result["labels"]} <= set(r["labels"])
                   for r in collection):
            raise ValueError(f"Missing independently located original FOS receipt for {n}")
    for family, ids in families:
        if family not in RESEARCH_PARTS:
            continue
        file = RESEARCH_PARTS[family]
        body = (package / "parts" / file).read_text(encoding="utf-8")
        for row in mapping:
            n = row.get("mother", row.get("supplements"))
            if n is None or n not in ids:
                continue
            label = row["label"]
            statement = re.search(r"\\begin\{theorem\}\[" + str(n) + r"，[^\]\n]+\]\\label\{"
                                  + re.escape(label) + r"\}.*?\\end\{theorem\}\s*"
                                  + r"\\begin\{proof\}.+?\\end\{proof\}", body, re.S)
            if not statement or not row["lean"]:
                raise ValueError(f"Missing numbered theorem and proof in {file}: {label}")
            if "mother" in row and (row.get("subject") != ids[n] or
                                    not all(row.get(key) for key in ("acceptance", "scope", "boundary"))):
                raise ValueError(f"Incomplete research acceptance or wrong family: {label}")
    return families


def family_table(families: list[tuple[str, dict[int, str]]], index: str = "") -> str:
    lines = ["| 一级研究族 | 母题数 | 母题编号及对象 |", "| --- | ---: | --- |"]
    for family, subjects in families:
        objects = "、".join(f"[{i} {title}]({index}#fos-{i:02})" for i, title in subjects.items())
        lines.append(f"| {family} | {len(subjects)} | {objects} |")
    lines.append("| **合计** | **44** | 编号 1 至 44 各出现一次。 |")
    return "\n".join(lines)


def replace_family_table(readme: Path, table: str) -> str:
    text = readme.read_text(encoding="utf-8")
    start = "<!-- research-families:begin -->"
    end = "<!-- research-families:end -->"
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) > text.index(end):
        raise ValueError(f"Expected one delimited research family table in {readme}")
    before, _, rest = text.partition(start)
    _, _, after = rest.partition(end)
    return before + start + "\n\n" + table + "\n\n" + end + after


def verify_collections(source_map: dict, labels: set[str], directory: Path | None) -> None:
    collections = source_map["collections"]
    if [c["file"] for c in collections] != ["G_Framework_Plus.txt", "G_Framework_Sample.txt", "G_Framework.txt"]:
        raise ValueError("Unexpected source collection order")
    for item in collections:
        lines = None
        if directory is not None:
            raw = (directory / item["file"]).read_bytes()
            if hashlib.sha256(raw).hexdigest() != item["sha256"]:
                raise ValueError(f"Source collection digest mismatch: {item['file']}")
            lines = raw.decode("utf-8-sig").splitlines()
        for loc in item["locations"]:
            first, last = loc["first"], loc["last"]
            if not (0 < first <= last and loc["labels"] and set(loc["labels"]) <= labels):
                raise ValueError(f"Unmapped source locator: {loc}")
            if lines is not None:
                member = next((s for s in reversed(lines[:first]) if re.fullmatch(r"[\w.-]+\.tex", s)), None)
                if member != loc["member"] or last > len(lines) or loc["anchor"] not in "\n".join(lines[first-1:last]):
                    raise ValueError(f"Source section mismatch: {loc}")


def lean_import_closure(roots: set[str]) -> set[str]:
    pending = list(roots)
    seen = set()
    while pending:
        module = pending.pop()
        if module == "Init" or module in seen:
            continue
        seen.add(module)
        path = LEAN.joinpath(*module.split(".")).with_suffix(".lean")
        pending.extend(re.findall(r"^import (\S+)", path.read_text(encoding="utf-8"), re.M))
    return seen


def check_build_entries() -> None:
    package = tomllib.loads((HERE / "lakefile.toml").read_text(encoding="utf-8"))
    libs = package.get("lean_lib", [])
    entries = ["GAlgebra", "GAlgebraPlus", "Audit", "PlusCLI"]
    if (package["name"] != "GAlgebraPlus" or package["srcDir"] != "lean"
            or package["defaultTargets"] != ["GAlgebra", "gplus"]
            or len(libs) != 1 or libs[0]["name"] != "GAlgebra"
            or libs[0]["roots"] != entries or libs[0]["globs"] != entries
            or package.get("lean_exe") != [{"name": "gplus", "root": "PlusCLI"}]):
        raise ValueError("Lake must build the unified Lean library, audit and executable")


def check_proof_dependencies(
    mapping: list[dict], declarations: dict[str, tuple[str, str, int]]
) -> set[str]:
    check_build_entries()
    named = {name for row in mapping for name in row["lean"]}
    if missing := named - declarations.keys():
        raise ValueError(f"Unknown Lean declaration(s): {sorted(missing)}")

    parts = {path.name: path.read_text(encoding="utf-8")
             for path in PARTS.glob("*.texinc") if path != TEX_MAP}
    finite_labels = {label for name in FINITE_ZETA_PARTS for label in TEX_LABEL.findall(parts[name])}
    finite_names = {name.removeprefix("GAlgebra.") for name, (_, file, _) in declarations.items()
                    if Path(file).stem == "ZetaWindow"}
    front = MANUSCRIPT.read_text(encoding="utf-8").split(r"\appendix", 1)[0]
    for name, contents in [(MANUSCRIPT.name, front), *parts.items()]:
        if name in FINITE_ZETA_PARTS:
            continue
        links = finite_labels.intersection(TEX_REFERENCE.findall(contents))
        inputs = {Path(target).name for target in re.findall(r"\\input\{([^{}]+)\}", contents)}
        finite_inputs = FINITE_ZETA_PARTS.intersection(inputs)
        inline = {entry.removeprefix("GAlgebra.") for entry in TEX_LEAN.findall(contents)}
        finite_reads = finite_names.intersection(inline)
        if links or finite_inputs or finite_reads:
            raise ValueError(f"{name} depends on finite zeta verification: "
                             f"{sorted(links | finite_inputs | finite_reads)}")

    main_modules = lean_import_closure({"GAlgebraPlus"})
    if FINITE_ZETA_MODULE in main_modules:
        raise ValueError("The proof library imports finite zeta verification")
    audited_modules = main_modules | lean_import_closure({FINITE_ZETA_MODULE})
    for row in mapping:
        modules = {f"GAlgebra.{Path(declarations[name][1]).stem}" for name in row["lean"]}
        allowed_modules = audited_modules if row["label"] in finite_labels else main_modules
        if missing := modules - allowed_modules:
            raise ValueError(f"{row['label']} maps outside its Lean imports: {sorted(missing)}")
    return finite_labels


def distinct_strings(values: object) -> bool:
    return (isinstance(values, list) and all(isinstance(s, str) and s.strip() for s in values)
            and len(values) == len(set(values)))


def check_layered_status(mapping: list[dict], declarations=None) -> list[dict]:
    """Validate the identities, evidence and scope of the registered research objects."""
    targets = [row for row in mapping if "mother" in row or "project_obligation" in row]
    by_label = {row["label"]: row for row in mapping}
    if declarations is None:
        declarations = read_lean_declarations()
    ids = sorted(row["mother"] for row in targets if "mother" in row)
    parents = [row for row in targets if "project_obligation" in row]
    if ids != list(range(1, 45)) or len(parents) != 1 or len(targets) != 45:
        raise ValueError("Expected subjects 1–44 and one PNP parent")
    for row in targets:
        status = row["layered_status"]
        lists = ("open_logical_obligations", "given_premises")
        if missing := [key for key in LAYER_KEYS if key not in status or (key not in lists and not status[key])]:
            raise ValueError(f"{row['label']}: missing scope fields {missing}")
        refs = status["evidence_refs"]
        if not distinct_strings(refs) or set(refs) - by_label.keys():
            raise ValueError(f"{row['label']}: invalid or repeated evidence reference")
        if not all(distinct_strings(status[key]) for key in lists):
            raise ValueError(f"{row['label']}: expected lists of premises and logical obligations")
        cross = status["cross_validation_status"]
        event = f"proof-index.md#event-{row['mother']:02d}" if "intrinsic_readback" in row else None
        if (not isinstance(cross, dict) or set(cross) != {"event", "requirements"}
                or cross["event"] != event or not distinct_strings(cross["requirements"])):
            raise ValueError(f"{row['label']}: invalid cross-validation record")
        evidence = status["discharged_premises"]
        if not isinstance(evidence, dict) or set(evidence) != {"lean", "tex"}:
            raise ValueError(f"{row['label']}: expected separate Lean and manuscript evidence")
        names = {name for ref in refs for name in by_label[ref]["lean"]}
        if (not distinct_strings(evidence["lean"]) or not distinct_strings(evidence["tex"])
                or not (evidence["lean"] or evidence["tex"])
                or any(name not in names or name not in declarations or declarations[name][0] != "theorem"
                       for name in evidence["lean"])):
            raise ValueError(f"{row['label']}: invalid premise evidence")
        if any(ref not in refs or not ref.startswith(("thm:", "prop:", "lem:", "cor:"))
               for ref in evidence["tex"]):
            raise ValueError(f"{row['label']}: invalid manuscript result")
        expected = [row["label"], *row.get("intrinsic_readback", {}).get("labels", [])]
        if "mother" in row:
            n = row["mother"]
            expected.extend(r["label"] for r in mapping if r.get("supplements") == n)
            if n == 8:
                expected.extend(["thm:grh-family-readback", "thm:xi-moment-readback"])
            if status["formalization_scope"] != row["lean"] or status["textual_proof_scope"] != refs:
                raise ValueError(f"{n}: inconsistent Lean or manuscript scope")
            if status["registered_statement"] != row["scope"] or status["original_status"] != row["boundary"]:
                raise ValueError(f"{n}: scope or original quantifiers differ from the subject record")
        else:
            expected.append("prop:p-equals-np-inclusion")
            pnp = row["project_obligation"]
            if (pnp["id"] != "PNP" or pnp["status"] != "待证"
                    or status["open_logical_obligations"] != [pnp["witness"]]):
                raise ValueError("PNP: missing uniform witness obligation")
            for key in ("original_status", "intrinsic_status", "readback_status"):
                if not any(status[key] in by_label[ref]["lean"] for ref in refs):
                    raise ValueError(f"PNP: unmapped declaration in {key}")
        if set(expected) != set(refs):
            raise ValueError(f"{row['label']}: incorrect subject or readback references")
    return targets


def kernel_output_locations(replay: Path | None = None) -> dict[str, dict[str, int]]:
    """Locate #check and #print axioms in the archived Audit.lean run only."""
    path = HERE.parent / "LEAN_BUILD_EVIDENCE.txt"
    lines = path.read_text(encoding="utf-8").splitlines()
    start = lines.index("$ lake env lean lean/Audit.lean") + 1
    checks, axioms = {}, {}
    for number, line in enumerate(lines[start:], start + 1):
        if line.startswith("$ "):
            break
        if line.startswith("GAlgebra."):
            name = line.split()[0].split(".{")[0]
            target = checks
        elif match := re.match(r"'(GAlgebra\.[^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[)", line):
            name = match[1]
            target = axioms
        else:
            continue
        if name in target:
            raise ValueError(f"Repeated Lean output for {name} at line {number}")
        target[name] = number
    if replay is not None:
        last = max(axioms.values())
        while last < len(lines) and lines[last].startswith(" "):
            last += 1
        recorded = lines[min(checks.values()) - 1:last]
        if replay.read_text(encoding="utf-8-sig").splitlines() != recorded:
            raise ValueError("Fresh Audit.lean output differs from the archived types or axioms")
    if checks.keys() != axioms.keys():
        raise ValueError("Incomplete Lean type or axiom output")
    return {name: {"check": line, "axioms": axioms[name]} for name, line in checks.items()}


def declaration_evidence(row: dict, declarations: dict) -> str:
    records = row["verification"]
    output = records["output"]
    links = []
    for name in row["lean"]:
        kind, file, line = declarations[name]
        record = records["declarations"][name]
        links.append(f"{kind} [`{name}`](lean/GAlgebra/{file}#L{line}) "
                     f"[类型]({output}#L{record['check']}) · [公理]({output}#L{record['axioms']})")
    return "<br>".join(links)


def tex_refs(labels: list[str]) -> str:
    return r"、\allowbreak ".join(r"\ref{" + label + "}" for label in labels)


def make_tex(source_map: dict, proof_map: list[dict], finite_labels: set[str]) -> str:
    head = r"""\section{公开文献与本文的对应构造}
\label{sec:sources}
表中列出指定版本的公开文献及其结构用途。定理的完整推导、实际适用域和终端前提见所列正文及附录。
\small
\begin{longtable}{@{}P{.13\textwidth}P{.48\textwidth}P{.30\textwidth}@{}}
\toprule 文献 & 公开构造的用途 & 本文位置\\\midrule
\endfirsthead
\toprule 文献 & 公开构造的用途 & 本文位置\\\midrule
\endhead
\bottomrule
\endlastfoot
"""
    sources = "\n".join(
        rf"\cite{{{item['key']}}} & {item['scope']} & {tex_refs(item['labels'])}\\"
        for item in source_map["references"]
    )
    middle = r"""
\end{longtable}
\normalsize

\section{正文结论与 Lean 声明逐项映射}
\label{sec:lean-map}
Lean 名称均在 \lean{GAlgebra} 命名空间。文件与行号见配套索引。
所用声明的类型及公理依赖在 \lean{Audit.lean} 中检查。
最后一列按实际声明类型标明 Lean 核验的结论及正文的证明环节。
附在 \(\mathrm P=\mathrm{NP}\) 母命题下的各条推导均可由「PNP 证明步骤」回到原题。
\smallskip
\noindent 配套索引按研究对象列出正文标签、Lean 声明的源码、类型与公理输出。解析输入及回读前提见各条正文。
\small
\begin{longtable}{@{}P{.09\textwidth}P{.55\textwidth}P{.29\textwidth}@{}}
\toprule 正文 & Lean 声明 & 证明覆盖\\\midrule
\endfirsthead
\toprule 正文 & Lean 声明 & 证明覆盖\\\midrule
\endhead
\bottomrule
\endlastfoot
"""
    proof_rows = []
    for row in proof_map:
        names = r"\par ".join(r"\lean{" + n.removeprefix("GAlgebra.") + "}" for n in row["lean"])
        scope = "有限核验。" if row["label"] in finite_labels else ""
        if row.get("proof_for") == "PNP":
            scope += r"\hyperref[def:p-equals-np]{PNP 证明步骤}。"
        proof_rows.append(rf"\ref{{{row['label']}}} & {names} & {scope}{row['note']}\\[.25em]")
    tail = r"""
\end{longtable}
\normalsize

\clearpage
\phantomsection
\addcontentsline{toc}{section}{参考文献}
\begingroup\small
\begin{thebibliography}{9}
\raggedright
\setlength{\itemsep}{0pt}
"""
    bibliography = []
    for item in source_map["references"]:
        title = item["title"].replace("—", "---").replace("–", "--")
        bibliography.append(
            rf"\bibitem{{{item['key']}}} {item['author']} ({item['year']}). \emph{{{title}}}."
            + "\n"
            + rf"\newblock Zenodo，{item['version']}。DOI：\url{{https://doi.org/{item['doi']}}}。"
        )
    return (head + sources + middle + "\n".join(proof_rows) + tail
            + "\n\n".join(bibliography) + "\n"
            + "\\end{thebibliography}\n\\endgroup\n")


def make_lean_audit(imports: list[str], mapping: list[dict]) -> str:
    checked = sorted({name for row in mapping for name in row["lean"]})
    rows = [
        *(f"import {module}" for module in imports),
        "",
        "-- Generated by check_mapping.py. Checks declarations cited in this part of the manuscript.",
        "",
    ]
    rows.extend(f"#check {name}" for name in checked)
    rows.append("")
    rows.extend(f"#print axioms {name}" for name in checked)
    return "\n".join(rows) + "\n"


def lean_links(declarations: dict[str, tuple[str, str, int]], names: list[str]) -> str:
    result = []
    for name in names:
        _, file, line = declarations[name]
        result.append(f"[{name.removeprefix('GAlgebra.')}](lean/GAlgebra/{file}#L{line})")
    return "<br>".join(result)


def manuscript_link(file: str, line: int, title: str | None = None) -> str:
    return f"[{title or Path(file).name + ':' + str(line)}]({file}#L{line})"


def finite_event_models(declarations: dict, subjects: dict, package: Path = HERE) -> dict[int, tuple[int, str]]:
    """Index concrete event windows by their actual Lean constructor-to-subject maps."""
    result = {}
    for declaration, carrier in [
        ("GAlgebra.Research.finite_drift_certificates", "DriftModel"),
        ("GAlgebra.Research.Physics.physics_event_certificates", "Trial"),
        ("GAlgebra.Research.Remaining.remaining_event_certificates", "Trial"),
    ]:
        _, file, line = declarations[declaration]
        source = (package / "lean/GAlgebra" / file).read_text(encoding="utf-8")
        cases = re.search(rf"\bdef\s+{carrier}\.subject\s*:\s*{carrier}\s*→\s*Nat[ \t]*(?::=[ \t]*)?\n"
                          r"((?:[ \t]+\|[^\n]+\n)+)", source)
        if cases is None:
            raise ValueError(f"Missing event subject map for {declaration}")
        arms = re.findall(r"((?:\|\s*\.\w+\s*)+)=>\s*(\d+)", cases[1])
        counts = Counter(int(n) for alternatives, n in arms for _ in re.findall(r"\.\w+", alternatives))
        if not counts or sum(counts.values()) != cases[1].count("|"):
            raise ValueError(f"Unrecognized event model in {file}")
        for n, count in counts.items():
            event = subjects[n]["intrinsic_readback"]
            if n in result or count != len(event.get("events", [event])):
                raise ValueError(f"Concrete models and registered events disagree for subject {n}")
            result[n] = (count, f"lean/GAlgebra/{file}#L{line}")
    return result


def direct_sources() -> tuple[dict[str, list[str]], list[str]]:
    """Keep cited works with their proofs and other external links with their use sites."""
    by_label = {}
    standalone = []
    for path in [MANUSCRIPT, *sorted(PARTS.glob("*.texinc"))]:
        if path == TEX_MAP:
            continue
        source = path.read_text(encoding="utf-8")
        blocks = [(b.start(), b.end(), labels[0]) for b in PROOF_BLOCK.finditer(source)
                  if len(labels := TEX_LABEL.findall(b[0])) == 1]
        file = "../" + path.name if path == MANUSCRIPT else path.relative_to(HERE).as_posix()
        for match in TEX_HREF.finditer(source):
            depth = 1
            for token in TEX_GROUP_TOKEN.finditer(source, match.end()):
                depth += (token[0] == "{") - (token[0] == "}")
                if depth == 0:
                    break
            else:
                raise ValueError(f"Unclosed link text in {file} at offset {match.start()}")
            url = re.sub(r"\\([%_&])", r"\1", match[1])
            title = " ".join(source[match.end():token.start()].split())
            title = re.sub(r"\\(?:emph|textit|textbf|texttt)\{([^{}]*)\}", r"\1", title)
            title = title.replace(r"\(", "").replace(r"\)", "").replace("--", "–").replace("|", r"\|")
            citation = f"[{title}]({url})"
            label = next((key for start, end, key in blocks if start <= match.start() < end), None)
            if label is None:
                line = source.count("\n", 0, match.start()) + 1
                standalone.append(f"| {manuscript_link(file, line)} | {citation} |")
            else:
                by_label.setdefault(label, []).append(citation)
    return by_label, standalone


def reference_index(
    locations: dict[str, tuple[str, int]], publications: dict[str, dict], proof_map: dict[str, dict],
    declarations: dict[str, tuple[str, str, int]],
) -> list[str]:
    rows = []
    for path in [MANUSCRIPT, *sorted(PARTS.glob("*.texinc"))]:
        if path == TEX_MAP or path.name == "internal_basis.texinc" or path.name in FINITE_ZETA_PARTS:
            continue
        source = path.read_text(encoding="utf-8")
        if path == MANUSCRIPT:
            source = source.split(r"\appendix", 1)[0]
            file = "../" + path.name
        else:
            file = path.relative_to(HERE).as_posix()
        seen = set()
        for match in TEX_REFERENCE.finditer(source):
            target = match[1]
            if target not in locations or locations[target][0] != "parts/internal_basis.texinc":
                continue
            line = source.count("\n", 0, match.start()) + 1
            if (line, target) in seen:
                continue
            seen.add((line, target))
            appendix = manuscript_link(*locations[target], target)
            lean = lean_links(declarations, proof_map[target]["lean"])
            rows.append(f"| {manuscript_link(file, line)} | {appendix} | {lean} |")
        proof_blocks = []
        for block in PROOF_BLOCK.finditer(source):
            labels = TEX_LABEL.findall(block[0])
            if len(labels) == 1:
                proof_blocks.append((block.start(), block.end(), labels[0]))
        for citation in TEX_CITE.finditer(source):
            keys = citation[1].split(",")
            offset = citation.start()
            line = source.count("\n", 0, offset) + 1
            label = next((name for start, end, name in proof_blocks if start <= offset < end), None)
            public = "<br>".join(public_location(publications[key.strip()]) for key in keys)
            if label is None:
                lean = "结构说明。文献与对应构造见下表。"
            else:
                lean = lean_links(declarations, proof_map[label]["lean"])
            rows.append(f"| {manuscript_link(file, line, label)} | {public} | {lean} |")
    return rows


def public_location(publication: dict) -> str:
    return (f"[{publication['doi']} {publication['version']}](https://doi.org/{publication['doi']})"
            f" · {publication['locator']}")


def pnp_obligation(
    mapping: list[dict], locations: dict[str, tuple[str, int]], package: Path = HERE
) -> tuple[dict, list[dict]]:
    roots = [row for row in mapping if row.get("project_obligation", {}).get("id") == "PNP"]
    if len(roots) != 1 or roots[0]["label"] != "def:p-equals-np":
        raise ValueError("PNP must have one original problem statement")
    root = roots[0]
    obligation = root["project_obligation"]
    if (obligation["statement"] != "P=NP" or obligation["family"] != "数理逻辑、可计算性与算法信息族"
            or obligation["status"] not in {"待证", "已证"}
            or "GAlgebra.Complexity.PEqualsNP" not in root["lean"] or not obligation["witness"]):
        raise ValueError("Invalid P=NP original problem registration")
    parent_file = package / locations[root["label"]][0]
    sections = {parent_file.name}
    for child in re.findall(r"^\\input\{GAlgebraPlus/parts/([^/{}]+\.texinc)\}", parent_file.read_text(encoding="utf-8"), re.M):
        sections.add(child)
    steps = [row for row in mapping if row.get("proof_for") == "PNP"]
    expected = {label for label, (file, _) in locations.items() if Path(file).name in sections}
    if ({root["label"], *(row["label"] for row in steps)} != expected
            or any("mother" in row or "supplements" in row or "project_obligation" in row for row in steps)):
        raise ValueError("Every PNP derivation must belong to its single parent obligation")
    return obligation, steps


def make_index(
    declarations: dict[str, tuple[str, str, int]], mapping: list[dict],
    finite_labels: set[str], locations: dict[str, tuple[str, int]], source_map: dict,
    families: list[tuple[str, dict[int, str]]],
) -> str:
    pnp, steps = pnp_obligation(mapping, locations)
    lines = [
        "# 正文与 Lean 声明索引", "",
        "[45 项研究对象](#研究对象证据索引)按正文标签连接 Lean 源码、类型和公理输出。"
        "原十四项按具体原命题和量词登记。[十四项进度表](README.md#原十四项证明义务进度表) · "
        "[定理与核验范围](#定理构造与核验范围) · [正文引用位置](#正文引用位置)", "",
        "## G-PDE 求解能力边界", "",
        "2026-12-05 收尾。主线按合法输入、富结构、读数与成本逐项验收。固定观测的同纤维反例界定该表示的读出能力，"
        "经典复杂度命题随特定全域位成本结论回读。[七项一般定理](parts/solver_boundary.texinc) · [整场回读与精度的四项定理](parts/joint_readback.texinc) · [总能量与最优仪器的六项定理](parts/energy_readback.texinc) · [原态替换和奇异谱的四项定理](parts/mode_order.texinc)", "",
        '<a id="pnp"></a>', "", "## 经典母命题 P=NP 的证明义务", "",
        f"目标定义为 `GAlgebra.Complexity.PEqualsNP`。3-SAT 归约所取见证为{pnp['witness']}"
        "[目标定义](#proof-def-p-equals-np) · [包含与等价的类型](#proof-prop-p-equals-np-inclusion)", "",
        "### 经 3-SAT 归约的二型 G-PDE 证明过程", "",
        f"本项的 {len(steps)} 条中间推导在定理表中以 [PNP 证明步骤](#proof-def-p-equals-np) 标记。"
        "[方向选择](#proof-thm-pnp-direction-choice) · [全域时间界](#proof-thm-pnp-witness-clock) · "
        "[剩余域与原式回读](#proof-thm-pnp-ordered-return)", "",
        "## 八个研究族与四十四个母题", "",
        "编号 1 至 44 的主归属见下表，跨族引用沿用同一编号。"
        + manuscript_link(*locations["prop:research-partition"], "正式稿分类与覆盖证明"), "",
        family_table(families), "",
        "相对原十四项具体义务，第 8 项和第 26 项已有直接对应。前三族净增 24 个母题，物理族增加 5 个，其余四族增加 13 个，累计净增 42 个母题。"
        "第 26 项的新残差判据计入回读结果，母题编号沿用 26。"
        "[八族逐项验收](#八族逐项验收) · [逐项事件与前提](#三十三项内蕴回读验收)", "",
        "## 各族的事件与有限模型", "",
        "母题按编号计一次，事件按该编号下的登记窗计数。最后一列只统计 Lean 从具体模型构造出整份有符号回执的登记窗。", "",
        "| 研究族 | 编号数 | 有事件的母题 | 登记事件 | 有限模型回执 |", "| --- | ---: | ---: | ---: | ---: |",
    ]
    publications = {item["key"]: item for item in source_map["references"]}
    proof_map = {item["label"]: item for item in mapping}
    subjects = {row["mother"]: row for row in mapping if "mother" in row}
    models = finite_event_models(declarations, subjects)
    totals = [0, 0, 0, 0]
    for family, ids in families:
        events = [subjects[n]["intrinsic_readback"] for n in ids if "intrinsic_readback" in subjects[n]]
        counts = [len(ids), len(events), sum(len(e.get("events", [e])) for e in events),
                  sum(models[n][0] for n in ids if n in models)]
        totals = [a + b for a, b in zip(totals, counts)]
        lines.append(f"| {family} | " + " | ".join(map(str, counts)) + " |")
    lines.append("| **合计** | " + " | ".join(f"**{n}**" for n in totals) + " |")
    conditional = sorted(n for n, row in subjects.items() if "intrinsic_readback" in row and n not in models)
    lines.extend(["", f"{totals[3]} 份有限模型回执覆盖 {len(models)} 个母题。下列 "
                  f"{len(conditional)} 项在各自的登记窗上使用通用充要定理，实际回放须给齐协议与逐叶凭据。"
                  + "、".join(f"[{n}](#event-{n:02})" for n in conditional) + "。"])
    lines.extend(["", '<a id="前三族逐项验收"></a>', '<a id="四族逐项验收"></a>',
                  '<a id="八族逐项验收"></a>', '<a id="分层证明状态"></a>',
                  '<a id="四十五项母命题的分层证明状态"></a>',
                  '<a id="证明层级与开放义务"></a>', '<a id="形式化范围与独立交叉验证"></a>', "",
                  "## 研究对象证据索引", "",
                  "正文标签链接到 TeX 定理及其证明。下方各映射列出 Lean 声明全名、源码、"
                  "`#check` 类型与 `#print axioms` 输出。事件另列适用窗、前提与回读。"
                  "[机器映射的字段与第 20 项示例](README.md#前提与证据字段) · "
                  "[秩一回读的检查命令](README.md#秩一回读) · [PNP](#layer-pnp)"])
    completed = [(family, ids) for family, ids in families if family in RESEARCH_PARTS]
    for family, ids in completed:
        lines.extend(["", f"### {family}", "",
                      "| 编号与对象 | 正文定理及对应声明 | 事件 |", "| --- | --- | --- |"])
        for n in ids:
            row = subjects[n]
            refs = row["layered_status"]["evidence_refs"]
            links = "<br>".join(f"[{proof_map[ref]['tex']['number']} · `{ref}`](#proof-{ref.replace(':', '-')})" for ref in refs)
            event = f"[前件与回读](#event-{n:02})" if "intrinsic_readback" in row else "—"
            lines.append(f'| <a id="fos-{n:02}"></a><a id="layer-{n:02}"></a>{n} {row["subject"]} | {links} | {event} |')
    lines.extend(["", '<a id="layer-pnp"></a>', "", "### PNP", "",
                  "[`GAlgebra.Complexity.PEqualsNP`](#proof-def-p-equals-np) · "
                  "[`GAlgebra.Complexity.equality_iff_np_subset_p`](#proof-prop-p-equals-np-inclusion) · "
                  "[3-SAT 归约与统一位成本前提](#pnp)"])
    lines.extend(["", '<a id="十五项内蕴回读验收"></a>', '<a id="二十项内蕴回读验收"></a>', "", "## 三十三项内蕴回读验收", "",
                  "35 个事件登记包含 18 个 A、5 个 B、8 个 AB、4 个 C。第 43 项的三个事件键分别取 0、1、2，母题计一次。"
                  "事件类型刻画指定实验窗。下表列出原对象回读定理的前件及结论。在原题假设内证成前件，即可在同一输入上施用回读。"
                  + manuscript_link(*locations["prop:research-event-readback"], "逐叶定理") + " · "
                  + manuscript_link(*locations["prop:research-physics-events"], "物理五项的实际回放") + " · "
                  + manuscript_link(*locations["prop:research-remaining-events"], "十三项的十五份回放"), "",
                  "| 母题 | 汇编事件与来源行 | 事件回执的依据 | 原对象回读类型 | 回读定理的前件 | 原对象上的结论 |",
                  "| --- | --- | --- | --- | --- | --- |"])
    generic = lean_links(declarations, ["GAlgebra.Research.certified_event_iff"])
    for family, ids in completed:
        for n in ids:
            result = subjects[n].get("intrinsic_readback")
            if result is None:
                continue
            links = "、".join(manuscript_link(*locations[name], "原定理" if i == 0 else "关联回读")
                             for i, name in enumerate(result["labels"]))
            a, b = result["source"]
            model = (f"[{models[n][0]} 份有限模型回执]({models[n][1]})" if n in models
                     else f"须给齐协议与逐叶凭据。{generic}")
            lines.append(f'| <a id="event-{n:02}"></a>[{n} {subjects[n]["subject"]}](#fos-{n:02}) '
                         f"| {result['type']}（{a}–{b}） | {model} | {result['kind']} | "
                         f"{result['premise']} | {result['conclusion']} {links} |")
    lines.extend(["", "## 正文引用位置", "", "| 正文调用处 | G 框架公开文献或内化附录 | 对应 Lean 声明 |",
                  "| --- | --- | --- |", *reference_index(locations, publications, proof_map, declarations)])
    inline, standalone = direct_sources()
    lines.extend(["", "定理中的直接文献链接列于下方对应行。前言及附录说明中单列的外部资料如下。", "",
                  "| 正文使用处 | 直接来源 |", "| --- | --- |", *standalone])
    lines.extend([
        "", "## 定理、构造与核验范围", "",
        "| TeX 定位 | 正文使用的公开文献或数学输入 | Lean 声明与位置 | 覆盖范围 |",
        "| --- | --- | --- | --- |",
    ])
    for row in mapping:
        label = row["label"]
        link = manuscript_link(*locations[label], f"{row['tex']['number']} · {label}")
        sources = "<br>".join([*(public_location(item) for item in publications.values() if label in item["labels"]),
                               *inline.get(label, [])])
        if not sources:
            sources = "正文推导及其中指明的数学输入" if ":research-" in label else "文稿推导"
        scope = "有限核验。" if label in finite_labels else ""
        if row.get("proof_for") == "PNP":
            scope += "[PNP 证明步骤](#pnp)。"
        anchor = "proof-" + label.replace(":", "-")
        lines.append(f'| <a id="{anchor}"></a>{link} | {sources} | {declaration_evidence(row, declarations)} | {scope}{row["note"]} |')
    lines.extend(["", "## Plus 内化构造的原稿定位", "",
                  "| 汇编及原文件 | 汇编行与原稿锚点 | 实际用途与正文 |", "| --- | --- | --- |"])
    for item in source_map["collections"]:
        for loc in item["locations"]:
            uses = "、".join(manuscript_link(*locations[k], k) for k in loc["labels"])
            lines.append(f"| {item['file']}<br>{loc['member']} | {loc['first']}–{loc['last']} "
                         f"· {loc['anchor']} | {loc['use']} · {uses} |")
    return "\n".join(lines) + "\n"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true", help="Regenerate the family table, index, appendix and audit")
    parser.add_argument("--source-dir", type=Path, help="Also verify collection bytes, original members and section anchors")
    parser.add_argument("--design-file", type=Path, help="Also verify the design conversation against the recorded input")
    parser.add_argument("--lean-output", type=Path, help="Compare a fresh UTF-8 Audit.lean run with every archived type and axiom")
    parser.add_argument("--tex-aux", type=Path, help="Verify or refresh the printed theorem numbers from the compiled manuscript")
    args = parser.parse_args()
    mapping = read_json(HERE / "proof-map.json")
    source_map = read_json(HERE / "sources.json")
    locations = manuscript_locations(mapping)
    verify_public_sources(source_map, set(locations))
    verify_collections(source_map, set(locations), args.source_dir)
    if args.design_file and hashlib.sha256(args.design_file.read_bytes()).hexdigest() != source_map["design_input"]["sha256"]:
        raise ValueError("Design input digest mismatch")
    declarations = read_lean_declarations()
    printed = {}
    if args.tex_aux:
        printed = dict(re.findall(r"^\\newlabel\{([^{}]+)\}\{\{([^{}]+)\}", args.tex_aux.read_text(encoding="utf-8"), re.M))
        if missing := locations.keys() - printed.keys():
            raise ValueError(f"Missing printed TeX numbers: {sorted(missing)}")
    output_lines = kernel_output_locations(args.lean_output)
    if set(output_lines) != {name for row in mapping for name in row["lean"]}:
        raise ValueError("Mapped declarations differ from archived Lean output")
    for row in mapping:
        label = row["label"]
        file, line = locations[label]
        number = printed.get(label) if args.tex_aux else row.get("tex", {}).get("number")
        if not number:
            raise ValueError(f"{label}: compile the manuscript and pass --tex-aux")
        row["tex"] = {"number": number, "source": f"{file}#L{line}"}
        row["verification"] = {"output": "../LEAN_BUILD_EVIDENCE.txt",
                               "declarations": {name: output_lines[name] for name in row["lean"]}}
    map_json = json.dumps(mapping, ensure_ascii=False, indent=2) + "\n"
    finite_labels = check_proof_dependencies(mapping, declarations)
    layered = check_layered_status(mapping, declarations)
    mapping.sort(key=lambda row: row["label"] in finite_labels)
    families = research_families(mapping)
    readme = HERE.parent / "README.md"
    outputs = {
        HERE / "proof-map.json": map_json,
        readme: replace_family_table(readme, family_table(families, "GAlgebraPlus/proof-index.md")),
        TEX_MAP: make_tex(source_map, mapping, finite_labels),
        LEAN_AUDIT: make_lean_audit(["GAlgebra", FINITE_ZETA_MODULE], mapping),
        HERE / "proof-index.md": make_index(declarations, mapping, finite_labels, locations, source_map, families),
    }
    for path, content in outputs.items():
        if args.write:
            with path.open("w", encoding="utf-8", newline="\n") as out:
                out.write(content)
        elif path.read_text(encoding="utf-8") != content:
            raise ValueError(f"Generated file differs: {path.name}")
    proofs = sum(kind == "theorem" for kind, _, _ in declarations.values())
    print(f"{len(source_map['references'])} public references, {len(mapping)} TeX mappings, "
          f"{proofs} Lean theorems, 0 main-route dependencies on finite zeta verification, "
          f"{len(layered)} research object records")


if __name__ == "__main__":
    main()


from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import tomllib

HERE = Path(__file__).resolve().parents[1] / "GAlgebraPlus"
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
}
TEX_LABEL = re.compile(r"\\label\{((?!sec:)[^{}]+)\}")
TEX_REFERENCE = re.compile(r"\\(?:auto|eq)?ref\{([^{}]+)\}")
TEX_CITE = re.compile(r"\\cite(?:\[[^]]*\])?\{([^{}]+)\}")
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


def read_lean_declarations() -> dict[str, tuple[str, str, int]]:
    declarations = {}
    for path in sorted((LEAN / "GAlgebra").glob("*.lean")):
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
    lakefile = (HERE / "lakefile.toml").read_text(encoding="utf-8")
    if re.search(r"^\s*(?:\[\[?\s*require\b|require\s*=)", lakefile, re.M):
        raise ValueError("Unexpected Lake dependency")
    manifest = HERE / "lake-manifest.json"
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


def manuscript_locations(mapping: list[dict]) -> dict[str, tuple[str, int]]:
    actual = {}
    for path in sorted(PARTS.glob("*.texinc")):
        if path == TEX_MAP:
            continue
        source = path.read_text(encoding="utf-8")
        for match in TEX_LABEL.finditer(source):
            label = match[1]
            if label in actual:
                raise ValueError(f"Repeated TeX label {label}")
            actual[label] = (path.relative_to(HERE).as_posix(), source.count("\n", 0, match.start()) + 1)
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
    if len(wanted) != 31 or sorted(r["mother"] for r in registered) != sorted(wanted):
        raise ValueError("Each of the 31 subjects in the four completed research families needs one acceptance entry")
    for outcome, ending in [("原问已答", "获得肯定答案"), ("原问已答（反例）", "由反例回答")]:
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
    printed = {s: [int(n) for n in ids.split(",")] for s, ids in
               re.findall(r"^[ \t]*(A|B|AB|C)&([\d,]+)&[01]+&[01]+&[01]+(?:\\\\)?$", tex, re.M)}
    intrinsic = {r["mother"]: r["intrinsic_readback"] for r in registered if "intrinsic_readback" in r}
    labels = {r["label"]: r for r in mapping}
    if (len(intrinsic) != 20 or groups != printed or set(groups) != set(schedules.values())
            or sorted(n for ids in groups.values() for n in ids) != sorted(intrinsic)):
        raise ValueError("Native source schedules must cover the same twenty subjects in TeX, Lean and the index")
    collection = read_json(package / "sources.json")["collections"][0]["locations"]
    for n, result in intrinsic.items():
        profile = result["type"]
        if (n not in groups[profile] or not result["premise"] or not result["conclusion"]
                or result["kind"] not in {"双向等价", "精确读数", "沿用既有回读"} or not result["labels"]):
            raise ValueError(f"Incomplete or mismatched native readback for {n}")
        for name in result["labels"]:
            if name not in labels or (n != 8 and n not in (labels[name].get("mother"), labels[name].get("supplements"))):
                raise ValueError(f"Missing original-domain readback for {n}: {name}")
        if not any([r["first"], r["last"]] == result["source"]
                   and r["anchor"] == f"FOS-{n:02} 唯一 {profile} 型命题"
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


def family_table(families: list[tuple[str, dict[int, str]]]) -> str:
    lines = ["| 一级研究族 | 母题数 | 母题编号及对象 |", "| --- | ---: | --- |"]
    for family, subjects in families:
        objects = "、".join(f"{i} {title}" for i, title in subjects.items())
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


def make_index(
    declarations: dict[str, tuple[str, str, int]], mapping: list[dict],
    finite_labels: set[str], locations: dict[str, tuple[str, int]], source_map: dict,
    families: list[tuple[str, dict[int, str]]],
) -> str:
    lines = [
        "# 正文与 Lean 声明索引", "",
        "正文与附录的 TeX 标签直接定位原式。正文的文献引用及内化附录调用均定位到使用行。"
        "研究族按母题编号登记，定理映射另列 Lean 核验的结论及正文的证明环节。"
        "声明类型和公理依赖在 Audit.lean 核验。原十四项的母体见证、回读及覆盖域见[专项进度表](README.md#原十四项证明义务进度表)。", "",
        "## 八个研究族与四十四个母题", "",
        "母题按研究对象各设一个主归属，跨族引用沿用原编号。前三族 26 项与物理族 5 项均有逐项验收记录，其余四族 13 项已归类。"
        + manuscript_link(*locations["prop:research-partition"], "正式稿分类与覆盖证明"), "",
        family_table(families), "",
        "相对原十四项具体义务，第 8 项和第 26 项已有直接对应。前三族净增 24 个母题，加入物理族后累计净增 29 个。"
        "第 26 项的新残差判据计入回读结果，母题编号沿用 26。"
        "[四族逐项验收](#四族逐项验收) · [物理族五项](#物理基础与量子理论族) · [二十项内蕴回读验收](#二十项内蕴回读验收)", "",
        "## 正文引用位置", "",
        "| 正文调用处 | 公开文献或内化附录 | Lean 声明 |", "| --- | --- | --- |",
    ]
    publications = {item["key"]: item for item in source_map["references"]}
    proof_map = {item["label"]: item for item in mapping}
    lines.extend(reference_index(locations, publications, proof_map, declarations))
    subjects = {row["mother"]: row for row in mapping if "mother" in row}
    lines.extend(["", '<a id="前三族逐项验收"></a>', "", "## 四族逐项验收", "",
                  "每个母题登记一次。原问指本行明确指定的数学题面。指定域记录实际取得见证的输入。"
                  "依赖的经典定理与 Lean 的核验范围见正文及下方映射。",
                  "原有十四项结果及硬球联合极限的补充见[专项进度表](README.md#原十四项证明义务进度表)。"])
    completed = [(family, ids) for family, ids in families if family in RESEARCH_PARTS]
    for family, ids in completed:
        lines.extend(["", f"### {family}", "",
                      "| 编号与母题 | 验收结论 | 已取得的见证与适用域 | 原问题的其余范围 |",
                      "| --- | --- | --- | --- |"])
        for n in ids:
            row = subjects[n]
            links = [manuscript_link(*locations[row["label"]], row["subject"])]
            links.extend(manuscript_link(*locations[r["label"]], r["supplement"])
                         for r in mapping if r.get("supplements") == n)
            lines.append(f"| {n} {' · '.join(links)} | {row['acceptance']} | {row['scope']} | {row['boundary']} |")
    lines.extend(["", '<a id="十五项内蕴回读验收"></a>', "", "## 二十项内蕴回读验收", "",
                  "十项 A 型、三项 B 型、六项 AB 型和一项 C 型采用同一逐叶定理。每行另列原对象的回读及其实际前提。"
                  "三个 B 型母题和五个物理母题均有从指定模型的原输入计算的完整 Lean 回执。"
                  + manuscript_link(*locations["prop:research-event-readback"], "逐叶定理") + " · "
                  + manuscript_link(*locations["prop:research-physics-events"], "物理五项的实际回放"), "",
                  "| 母题 | 汇编事件与来源行 | 回读结果类型 | 母体前提 | 原对象上的结论 |",
                  "| --- | --- | --- | --- | --- |"])
    for family, ids in completed:
        for n in ids:
            result = subjects[n].get("intrinsic_readback")
            if result is None:
                continue
            links = "、".join(manuscript_link(*locations[name], "原定理" if i == 0 else "关联回读")
                             for i, name in enumerate(result["labels"]))
            a, b = result["source"]
            lines.append(f"| {n} {subjects[n]['subject']} | {result['type']}（{a}–{b}） | {result['kind']} | "
                         f"{result['premise']} | {result['conclusion']} {links} |")
    lines.extend([
        "", "## 定理、构造与核验范围", "",
        "| TeX 定位 | 公开文献定位 | Lean 声明与位置 | 覆盖范围 |",
        "| --- | --- | --- | --- |",
    ])
    for row in mapping:
        label = row["label"]
        link = manuscript_link(*locations[label], label)
        sources = "<br>".join(public_location(item) for item in publications.values()
                               if label in item["labels"])
        if not sources:
            sources = "正文推导及其中指明的数学输入" if ":research-" in label else "文稿推导"
        scope = "有限核验。" if label in finite_labels else ""
        anchor = "proof-" + label.replace(":", "-")
        lines.append(f'| <a id="{anchor}"></a>{link} | {sources} | {lean_links(declarations, row["lean"])} | {scope}{row["note"]} |')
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
    args = parser.parse_args()
    mapping = read_json(HERE / "proof-map.json")
    source_map = read_json(HERE / "sources.json")
    locations = manuscript_locations(mapping)
    verify_public_sources(source_map, set(locations))
    verify_collections(source_map, set(locations), args.source_dir)
    if args.design_file and hashlib.sha256(args.design_file.read_bytes()).hexdigest() != source_map["design_input"]["sha256"]:
        raise ValueError("Design input digest mismatch")
    declarations = read_lean_declarations()
    finite_labels = check_proof_dependencies(mapping, declarations)
    mapping.sort(key=lambda row: row["label"] in finite_labels)
    families = research_families(mapping)
    readme = HERE.parent / "README.md"
    outputs = {
        readme: replace_family_table(readme, family_table(families)),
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
          f"{proofs} Lean theorems, 0 main-route dependencies on finite zeta verification")


if __name__ == "__main__":
    main()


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
    "original_status", "open_logical_obligations", "discharged_premises",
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


def _text_fields(value):
    """收集登记数据中的全部字符串，用于「待证」关键字的作用域约束。"""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for child in value.values():
            yield from _text_fields(child)
    elif isinstance(value, list):
        for child in value:
            yield from _text_fields(child)


def check_layered_status(mapping: list[dict]) -> list[dict]:
    """检查 45 项母命题的分层登记一致性，并给出六类文档负对照。

    本函数只检查登记结构与证据关联，不判定任意数学证明的真实性。
    """
    targets = [row for row in mapping if "mother" in row or "project_obligation" in row]
    ids = sorted(row["mother"] for row in targets if "mother" in row)
    pnp = [row for row in targets if row.get("project_obligation", {}).get("id") == "PNP"]
    if ids != list(range(1, 45)) or len(pnp) != 1 or len(targets) != 45:
        raise ValueError("Layered status requires 44 unique mothers plus the single PNP mother")
    verdicts = Counter(row.get("mother_verdict") for row in targets)
    if verdicts != Counter({"已得证": 44, "待证": 1}):
        raise ValueError(f"Mother verdicts must be 44 proven plus 1 open (PNP): {dict(verdicts)}")
    for row in targets:
        number = row.get("mother", "PNP")
        # 关键字作用域：「待证」仅用于唯一 PNP 母命题。44 项已得证母题的
        # 任何登记字段（含 boundary、note 与 12 个分层字段）均不得出现该词；
        # 向更强经典结论扩展的覆盖边界使用「未闭合义务」等术语。
        if "project_obligation" not in row:
            hits = [text[:40] for text in _text_fields(row) if "待证" in text]
            if hits:
                raise ValueError(f"{number}: '待证' reserved for PNP; found in {hits}")
        expected_verdict = "待证" if "project_obligation" in row else "已得证"
        if row.get("mother_verdict") != expected_verdict:
            raise ValueError(f"{number}: mother verdict {row.get('mother_verdict')} != {expected_verdict}")
        status = row.get("layered_status")
        if not isinstance(status, dict):
            raise ValueError(f"{number}: missing layered_status")
        if missing := [key for key in LAYER_KEYS if not status.get(key)]:
            raise ValueError(f"{number}: incomplete layered status {missing}")
        original = status["original_status"]
        claims_done = "证毕" in original and "不登记" not in original and "不得登记" not in original
        if claims_done:
            # 负对照一：仅有等价定理或缺少前提解除依据，不得登记原命题证毕。
            if "证毕" in status["readback_status"] and "尚未" in status["open_logical_obligations"]:
                raise ValueError(f"{number}: equivalence alone cannot close the original statement")
            if "尚未" in status["open_logical_obligations"] and "解除" not in status["discharged_premises"]:
                raise ValueError(f"{number}: undischarged premise blocks unconditional reading")
            # 负对照二：声称证毕必须能定位母体证明与回读证据。
            if row["label"] not in status["evidence_refs"]:
                raise ValueError(f"{number}: original-status claim lacks a locatable evidence reference")
        # 负对照三：有限实例回执不得替代全称证明。
        if "实例回执" in original and "证毕" in original and "不" not in original:
            raise ValueError(f"{number}: finite instance evidence cannot close a universal statement")
        # 负对照四：原始 boundary 中的未闭合内容不得在分层登记中被无依据删除。
        if status["open_logical_obligations"].startswith("无。") and any(
            token in row.get("boundary", "") for token in ("未闭合", "尚未", "另需", "须另行")
        ):
            raise ValueError(f"{number}: open obligation removed without a discharge record")
        # 负对照五：PNP 局部成果不得升级唯一母命题。
        if "project_obligation" in row and "待证" not in original:
            raise ValueError("PNP: local derivations cannot upgrade the single mother proposition")
        # 负对照六：正文证明不得无依据登记为完整 Lean 形式化。
        if "正文" in status["textual_proof_scope"] and "Lean 实际核验" not in status["formalization_scope"]:
            raise ValueError(f"{number}: textual proof registered without a Lean scope record")
        # 规则三：母空间逻辑未闭合义务与原空间交叉验证待完成分列，不共用字段。
        if "待证" in status["cross_validation_status"] and "不" not in status["cross_validation_status"]:
            raise ValueError(f"{number}: cross validation recorded as a logical obligation")
        # 规则五：已证回读定理不得登记为未证，但也不得替代内蕴证明。
        if "已证" in status["readback_status"] and "尚未证明" in original and "不" not in original:
            raise ValueError(f"{number}: proved readback registered as unproved")
        # 规则七：无穷量词证明不得附加强制逐实例枚举义务。
        if any(token in status["open_logical_obligations"] for token in ("逐一枚举", "逐个实例回执", "全部实例回执")):
            raise ValueError(f"{number}: instance enumeration imposed on a universal proof")
        # 负对照：已证全称定理不得因缺少实例回执被降级。
        if "实例回执" in original and any(t in original for t in ("未证", "降级")) and "不" not in original:
            raise ValueError(f"{number}: universal theorem downgraded for missing instance receipts")
    return targets


def layered_proof_rows(targets: list[dict]) -> list[str]:
    """渲染证明层级表：内蕴、回读、原命题与开放义务。"""
    lines = [
        "| 编号与母题 | 母空间内蕴证明状态 | 回读定理状态 | 经典原命题状态 | 尚未解除的内部逻辑义务 |",
        "| --- | --- | --- | --- | --- |",
    ]
    for row in sorted(targets, key=lambda r: (r.get("mother", 45))):
        number = row.get("mother", "PNP")
        status = row["layered_status"]
        title = f"{number} {row.get('subject', 'P=NP')}（母命题{row.get('mother_verdict')}）"
        anchor = f'<a id="layer-{number:02d}"></a>' if isinstance(number, int) else '<a id="layer-pnp"></a>'
        link = f"#proof-{row['label'].replace(':', '-')}" if "project_obligation" in row else f"#fos-{number:02d}"
        lines.append(
            f"| {anchor}[{title}]({link}) | {status['intrinsic_status']} | {status['readback_status']} | "
            f"{status['original_status']} | {status['open_logical_obligations']} |"
        )
    return lines


def layered_coverage_rows(targets: list[dict]) -> list[str]:
    """渲染覆盖与验证表：形式化范围、正文范围、交叉验证、工程兑现与证据。"""
    lines = [
        "| 编号 | Lean 实际核验范围 | TeX 正文承担范围 | 原空间交叉验证 | 工程兑现 | 证据定位与已解除前提 |",
        "| --- | --- | --- | --- | --- | --- |",
    ]
    for row in sorted(targets, key=lambda r: (r.get("mother", 45))):
        number = row.get("mother", "PNP")
        status = row["layered_status"]
        lines.append(
            f"| {number} | {status['formalization_scope']} | {status['textual_proof_scope']} | "
            f"{status['cross_validation_status']} | {status['implementation_status']} | "
            f"{status['evidence_refs']}。已解除前提：{status['discharged_premises']} |"
        )
    return lines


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
\noindent 四十五项母命题的内蕴证明、回读定理、原命题状态、开放逻辑义务、形式化范围与原空间交叉验证由同一证明映射元数据的 \texttt{layered\_status} 字段逐项登记，生成于配套证明索引的分层证明状态表。内核通过只核定本表所列声明的类型与公理依赖，不自动证明形式命题与自然语言原题等价；正文承担的连续分析另行登记，原空间交叉验证未完成不扣减已闭合的母空间结论。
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
        "按编号查母题的题面、已得见证和原问边界。定理表逐条列出正文使用的数学输入、Lean 声明及其证明范围。"
        "原十四项按具体原命题和量词登记。[十四项进度表](README.md#原十四项证明义务进度表) · "
        "[定理与核验范围](#定理构造与核验范围) · [正文引用位置](#正文引用位置)", "",
        "## G-PDE 求解能力边界", "",
        "2026-12-05 收尾。主线按合法输入、富结构、读数与成本逐项验收。固定观测的同纤维反例界定该表示的读出能力，"
        "经典复杂度命题随特定全域位成本结论回读。[七项一般定理](parts/solver_boundary.texinc) · [整场回读与精度的四项定理](parts/joint_readback.texinc) · [总能量与最优仪器的六项定理](parts/energy_readback.texinc) · [原态替换和奇异谱的四项定理](parts/mode_order.texinc)", "",
        '<a id="pnp"></a>', "", "## 经典母命题 P=NP 的证明义务", "",
        f"**原命题{pnp['status']}。** 项目在{pnp['family']}另登记一项经典母命题。与基础障碍谱的 44 项合计 45 项。"
        f"本项母体见证为{pnp['witness']}[原题](#proof-def-p-equals-np) · [正向回读](#proof-prop-p-equals-np-inclusion)", "",
        "### 经 3-SAT 归约的二型 G-PDE 证明过程", "",
        f"本项的 {len(steps)} 条中间推导均归入母命题 PNP。其结果按各自的覆盖域验收，义务总表只计一次 $P=NP$。"
        "[确定性包含与正向回读](#proof-prop-p-equals-np-inclusion) · [正交消元](#proof-thm-sat-walsh-readback) · "
        "[换位修复](#proof-thm-sat-orbit-readback) · [容量回读](#proof-thm-sat-capacity-matching) · "
        "[零残差判据](#proof-thm-sat-method-compactness) · [固定时钟反例](#proof-prop-sat-shadow-residual) · "
        "[误判语言归约](#proof-thm-sat-residual-complete) · [障碍方程的唯一解](#proof-thm-sat-eikonal-unique) · "
        "[多项式时间求值与原命题](#proof-thm-sat-eikonal-uniform) · [最小割求值](#proof-thm-sat-eikonal-cut) · "
        "[剩余域的图割边界](#proof-prop-sat-eikonal-boundary) · "
        "[三阶表](#proof-thm-pnp-signature) · [单格归约](#proof-thm-pnp-one-cell) · [四面更新](#proof-thm-pnp-four-faces) · "
        "[仿射消元与拼接](#proof-thm-pnp-affine-join) · [显式表的宽度下界](#proof-prop-pnp-join-width) · "
        "[任意元数的投影约束](#proof-thm-pnp-gate-projection) · [函数位消去与 Horn 求解](#proof-thm-pnp-wire-repair) · "
        "[合成程序的未决域](#proof-thm-pnp-wire-residual) · [固定程序的全域判据](#proof-thm-pnp-witness-clock) · "
        "[全部肯定输入的编码界](#proof-thm-pnp-model-code) · [直接编码的长度下界](#proof-prop-pnp-witness-limit) · "
        "[汉明球全域时间界](#proof-thm-pnp-hamming-cover) · [正交方向选择](#proof-thm-pnp-direction-choice) · "
        "[子句计数规则的误判域](#proof-prop-pnp-direction-score) · [原模型与仿射计数](#proof-thm-pnp-affine-face-count) · "
        "[截断证书的数量界](#proof-thm-pnp-bonferroni-limit) · [互异支撑归约](#proof-prop-pnp-free-cubic) · "
        "[低阶矩相同的奇偶环](#proof-thm-pnp-cycle-moments) · [原子句窗口的仿射闭合](#proof-thm-pnp-window-hull) · "
        "[可见坐标计数](#proof-thm-pnp-observed-rank) · [局部仿射闭合的未决域](#proof-thm-pnp-window-obstruction) · "
        "[校验方程与精确解](#proof-thm-pnp-syndrome-spectrum) · [子空间合并与四点修复](#proof-thm-pnp-syndrome-fusion) · "
        "[实际原式的求和下界](#proof-thm-pnp-syndrome-raw-domain) · [局部自由的校验码](#proof-thm-pnp-syndrome-code-distance) · "
        "[判定位与完美匹配](#proof-thm-pnp-parity-matching) · [无损图表示](#proof-thm-pnp-parity-graphic) · "
        "[原式自旋能量](#proof-thm-pnp-parity-spin) · [全部校验值的正性](#proof-thm-pnp-parity-support) · "
        "[互补门写回与父公式求值](#proof-thm-pnp-parity-parent) · "
        "[带权零损失与最小割](#proof-thm-pnp-cut-energy) · [最大支集及二文字投影](#proof-thm-pnp-cut-projection) · [多数投影的覆盖下界](#proof-thm-pnp-cut-majority) · [部分赋值与匹配剥离](#proof-thm-pnp-cut-fixing) · [联合修复的剩余域](#proof-thm-pnp-cut-residual) · "
        "[边界表的逐赋值回读](#proof-thm-pnp-boundary-table) · [割点分解与位成本](#proof-thm-pnp-boundary-blocks) · [整立方体的延拓](#proof-thm-pnp-boundary-cube) · [局部最大支集](#proof-thm-pnp-scoped-fixing) · [非空修复的全支集归约](#proof-thm-pnp-fixing-support) · "
        "[二文字代换](#proof-thm-pnp-implication-quotient) · [私有变量消元](#proof-thm-pnp-private-resolution) · [共同平移群](#proof-thm-pnp-translation-quotient) · [同纤维双位延拓](#proof-thm-pnp-pair-fibre) · [无标签份额商](#proof-thm-pnp-share-inverse) · [零平移剩余域](#proof-thm-pnp-rigid-parity) · "
        "[仿射投影与钉位](#proof-thm-pnp-affine-fibre) · [独立代表及最小核心](#proof-thm-pnp-affine-transversal) · [环编码的原式恢复](#proof-thm-pnp-affine-ring) · [三角选择的回代](#proof-thm-pnp-affine-cascade) · [多子句联合回代](#proof-thm-pnp-boolean-pullback) · [满秩核心的模型数](#proof-thm-pnp-witness-span) · "
        "[六个分型方程](#proof-thm-pnp-six-field) · [乙型与原命题](#proof-thm-pnp-six-separator) · [共同方向的自动求解](#proof-thm-pnp-six-directions) · [整族判定与维数边界](#proof-prop-pnp-six-directions-limit) · "
        "[逐纤维平移商](#proof-thm-pnp-median-period) · [共同坐标的完整识别](#proof-thm-pnp-median-frame) · [在原式上解两乙型](#proof-thm-pnp-median-source) · [大围长等值端口](#proof-thm-pnp-median-port) · [固定观测秩的阈值等价](#proof-thm-pnp-median-girth) · [整体能量与写回](#proof-thm-pnp-median-energy) · "
        "[双端边界与六行写回](#proof-thm-pnp-port-fibre) · [三点连通等式网](#proof-thm-pnp-port-woven) · [割多面体零面](#proof-thm-pnp-port-cutface) · [高围长有理二阶矩](#proof-thm-pnp-port-wave) · [九度双端归约](#proof-thm-pnp-port-degree) · [严格正定的未决域](#proof-thm-pnp-port-residual) · "
        "[投影与最细直和](#proof-thm-pnp-affine-port-factors) · [四端奇偶与平方和](#proof-thm-pnp-affine-port-parity) · [正定矩承诺内的可解族](#proof-thm-pnp-affine-port-girth) · [任意边界的秩下界](#proof-thm-pnp-affine-port-limit) · "
        "[五块求值与原字拼接](#proof-thm-pnp-separator-evaluation) · [全九度高围长的可解族](#proof-thm-pnp-separator-regular) · [普通归结的宽度与长度下界](#proof-thm-pnp-separator-width) · [五块求值后的实际剩余域](#proof-thm-pnp-separator-limit) · "
        "[删行后重算法空间边界](#proof-thm-pnp-return-field) · [五点连通未决域的两端回读](#proof-thm-pnp-return-connected) · "
        "[基数与割代价的场根](#proof-thm-pnp-balanced-field) · [低代价割与森林的统一求值](#proof-thm-pnp-balanced-evaluate) · [仿射三元系中的两乙根](#proof-thm-pnp-balanced-steiner) · [近常权割的全域边界](#proof-thm-pnp-balanced-limit) · "
        "[两位最优关系的整数判据](#proof-thm-pnp-fold-envelope) · [多数纤维与缺行的精确界](#proof-thm-pnp-majority-round) · [无共同截面的两乙原根](#proof-thm-pnp-majority-latin) · [九位与十位的局部边界](#proof-thm-pnp-fold-limit) · "
        "[共同下降与联合翻转](#proof-thm-pnp-joint-settle) · [外部场的精确续接](#proof-thm-pnp-exterior-transfer) · [高围长条带的两端](#proof-thm-pnp-exterior-strip) · [任意次序的外部场下界](#proof-thm-pnp-exterior-limit) · [唯一一错原字与判定](#proof-thm-pnp-isolated-word) · "
        "[五点路径三次相位](#proof-thm-pnp-cubic-source) · [带符号场的截面秩](#proof-thm-pnp-cubic-transfer) · [仿射降次的最小余维](#proof-thm-pnp-cubic-sections) · [连通相位的全域边界](#proof-thm-pnp-cubic-grid) · [非零场与原模型投影](#proof-thm-pnp-cubic-support) · [任一次序的非零场障碍与奇偶修复](#proof-thm-pnp-cubic-parity-grid) · "
        "[保计数的二次约束与公共平移](#proof-thm-pnp-quadratic-source) · [字符计数与秩阈值](#proof-thm-pnp-quadratic-characters) · [有限域乘法恢复](#proof-thm-pnp-quadratic-field) · [固定余维的稀疏迹判定](#proof-thm-pnp-quadratic-trace) · [不限余维的二次迹计数](#proof-thm-pnp-quadratic-parameter) · [余维一的正反端](#proof-thm-pnp-quadratic-sharp) · "
        "[极化的中心代数](#proof-thm-pnp-polar-centroid) · [域乘积的奇数原像](#proof-thm-pnp-polar-field-product) · [平方零层的联合写回](#proof-thm-pnp-polar-dual-layer) · [平方零乘法的全域归约](#proof-thm-pnp-polar-dual-universal) · [有限秩奇偶约束](#proof-thm-pnp-polar-observation-closure) · [两次观测的匹配判定](#proof-thm-pnp-polar-observation-matching) · [三次观测的全域归约](#proof-thm-pnp-polar-three-occurrences) · "
        "[原模型与整数单位盒](#proof-thm-pnp-box-source) · [整数格的精确坐标像](#proof-thm-pnp-box-lattice) · [有理盒的多项式位判定](#proof-thm-pnp-box-rational) · [等模列基与定数删列](#proof-thm-pnp-box-equimodular) · [二坐标投影的界限](#proof-thm-pnp-box-pair-barrier) · [单个越界坐标的归约](#proof-thm-pnp-box-one-defect) · [三倍重数的原式证书](#proof-thm-pnp-box-residue) · "
        "[私有选择的宽三投影](#proof-thm-pnp-choice-blocks) · [无标记的首真观测](#proof-thm-pnp-choice-inverse) · [原行传播证书](#proof-thm-pnp-choice-replay) · [整格最低能量](#proof-thm-pnp-choice-energy) · [单温度的热转移](#proof-thm-pnp-choice-heat) · [目标余类的稀疏求解](#proof-thm-pnp-choice-quotient) · [有限群的区分界](#proof-thm-pnp-choice-collision) · "
        "[原式与整格的二次能量](#proof-thm-pnp-roof-source) · [互补割的整张最小面](#proof-thm-pnp-roof-face) · [持续钉位与割差预算](#proof-thm-pnp-roof-gap) · [长复制链的两种端点](#proof-thm-pnp-roof-wires) · [线性割差的全域归约](#proof-thm-pnp-roof-deficit) · [钝角格的最低点](#proof-thm-pnp-roof-voronoi) · [正对角度量的超基障碍](#proof-thm-pnp-roof-obstruction) · "
        "[三色位点的运输与钉位](#proof-thm-pnp-palette-source) · [影点覆盖的相位下降](#proof-thm-pnp-palette-shadow) · [二文字并的精确识别](#proof-thm-pnp-palette-union) · [共享双坐标的袋求值](#proof-thm-pnp-palette-bags) · [两侧匹配的全域归约](#proof-thm-pnp-palette-matching) · [无界相位的连通原式](#proof-thm-pnp-palette-shared) · "
        "[三位边值的全部关系](#proof-thm-pnp-interface-three) · [任意宽不全等消元](#proof-thm-pnp-interface-elimination) · [同法向排除余类](#proof-thm-pnp-interface-cosets) · [始终可行的三位格](#proof-thm-pnp-interface-switch) · [无界奇偶接口](#proof-thm-pnp-interface-parity) · [紧行数时钟与原式回放](#proof-thm-pnp-interface-clock) · "
        "[二维相反对回读](#proof-thm-pnp-gram-plane) · [六方向相等线](#proof-thm-pnp-gram-wire) · [三维整核全域等价](#proof-thm-pnp-gram-universal) · [四面识别与匹配](#proof-thm-pnp-gram-matching) · [整数最少违行](#proof-thm-pnp-gram-minimum) · "
        "[六型上卷与写回](#proof-thm-pnp-interval-roll) · [区间场的精确谱](#proof-thm-pnp-interval-spectrum) · [双路径完全判据](#proof-thm-pnp-interval-paths) · [避路与最大可行集](#proof-thm-pnp-interval-avoid) · [反链合并与超额行数](#proof-thm-pnp-interval-frontier) · [两种无环全域归约](#proof-thm-pnp-interval-universal) · [共同半整数内点](#proof-thm-pnp-interval-half) · "
        "[四点距离场的变分等值](#proof-thm-pnp-metric-projection) · [近远边的精确半径](#proof-thm-pnp-metric-parity) · [两端口的最短路复合](#proof-thm-pnp-metric-glue) · [七状态锐间隔](#proof-thm-pnp-metric-seven) · [对径整数权不等式](#proof-thm-pnp-metric-hyper) · [真度量随附的全域归约](#proof-thm-pnp-metric-proper) · [Poisson 整场误差的两档等价](#proof-thm-pnp-joint-poisson) · [原表预算与共同余域](#proof-thm-pnp-joint-budget) · [总能量标定的紧窗口](#proof-thm-pnp-energy-window) · [原分量与两端写回](#proof-thm-pnp-energy-return) · [互补截面与最终回执](#proof-thm-pnp-ordered-return)", "",
        "## 八个研究族与四十四个母题", "",
        "全部 44 个母题均有逐项证明和验收记录。每个编号以下列研究对象为主归属，跨族引用沿用该编号。"
        + manuscript_link(*locations["prop:research-partition"], "正式稿分类与覆盖证明"), "",
        family_table(families), "",
        "相对原十四项具体义务，第 8 项和第 26 项已有直接对应。前三族净增 24 个母题，物理族增加 5 个，其余四族增加 13 个，累计净增 42 个母题。"
        "第 26 项的新残差判据计入回读结果，母题编号沿用 26。"
        "[八族逐项验收](#八族逐项验收) · [逐项事件与前提](#三十三项内蕴回读验收)", "",
        "## 各族的事件与有限模型", "",
        "母题按编号计一次，事件按该编号下的登记窗计数。最后一列只统计 Lean 从具体模型构造出整份有符号回执的登记窗。", "",
        "| 研究族 | 已验收母题 | 有事件的母题 | 登记事件 | 有限模型回执 |", "| --- | ---: | ---: | ---: | ---: |",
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
    lines.extend(["", '<a id="前三族逐项验收"></a>', '<a id="四族逐项验收"></a>', "", "## 八族逐项验收", "",
                  f"**{READBACK_PRINCIPLE}** 在原题假设内证得覆盖原量词的母体见证并施用已证正向回读，原题即在同一次回读处证毕。"
                  "每个母题登记一次。原问指本行明确指定的数学题面。指定域记录实际取得见证的输入。"
                  "依赖的经典定理与 Lean 的核验范围见正文及下方映射。[原题验收标准](README.md#验收标准)",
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
            evidence = f" · [分型前提](#event-{n:02})" if "intrinsic_readback" in row else ""
            lines.append(f'| <a id="fos-{n:02}"></a>{n} {" · ".join(links)}{evidence} | '
                         f"{row['acceptance']} | {row['scope']} | {row['boundary']} |")
    layered = [row for row in mapping if "mother" in row or "project_obligation" in row]
    lines.extend([
        "", '<a id="分层证明状态"></a>', "", "## 四十五项母命题的分层证明状态", "",
        f"**{LAYER_PRINCIPLE}** 本表由 `proof-map.json` 的 `layered_status` 字段生成，"
        "与 `proof-index.md`、`mapping.texinc` 共用同一元数据来源。"
        "**母命题严格计 45 项：44 项基础母题均已按各自登记的定理陈述得证，唯一待证母命题为 P=NP。**"
        "「指定域已证」「双向等价已证」「精确读数」等是各项的验收类型与覆盖域，不改变各项已得证的登记状态；"
        "尚未解除的内部逻辑义务描述的是向更强经典原题结论扩展时的覆盖边界，不改变该项母命题已得证的统计状态。"
        "原十四项、G-PDE 能力边界与 A/B/AB/C 事件均按自身层级登记，不重复计数。", "",
        "### 证明层级与开放义务", "",
    ])
    lines.extend(layered_proof_rows(layered))
    lines.extend(["", "### 形式化范围与独立交叉验证", "",
                  "Lean 核验范围与 TeX 正文证明范围分别登记。有限模型回执只覆盖所列登记窗，"
                  "不作为全称数学命题成立的依据；交叉验证未完成不否定已闭合的母空间证明。", ""])
    lines.extend(layered_coverage_rows(layered))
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
        link = manuscript_link(*locations[label], label)
        sources = "<br>".join([*(public_location(item) for item in publications.values() if label in item["labels"]),
                               *inline.get(label, [])])
        if not sources:
            sources = "正文推导及其中指明的数学输入" if ":research-" in label else "文稿推导"
        scope = "有限核验。" if label in finite_labels else ""
        if row.get("proof_for") == "PNP":
            scope += "[PNP 证明步骤](#pnp)。"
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
    layered = check_layered_status(mapping)
    mapping.sort(key=lambda row: row["label"] in finite_labels)
    families = research_families(mapping)
    readme = HERE.parent / "README.md"
    outputs = {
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
          f"{len(layered)} layered mother statuses")


if __name__ == "__main__":
    main()


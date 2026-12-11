"""Check Markdown navigation, research article format and the repository-wide obligation audit."""
import argparse
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import unquote, urlsplit

from check_mapping import LAYER_PRINCIPLE, READBACK_PRINCIPLE, check_layered_status, read_json, research_families

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\]\((?:<([^>\n]+)>|((?:\\.|[^()\s]|\([^()\s]*\))+))\)")
LINE_RANGE = re.compile(r"L(\d+)(?:-L?(\d+))?")
BANNED_PHRASING = ("待见证", "尚需实际见证", "仍需原域见证", "全域见证尚缺")


@cache
def lines(path: Path) -> list[str]:
    return path.read_text(encoding="utf-8-sig").splitlines()


def prose(path: Path):
    fence = ""
    for number, line in enumerate(lines(path), 1):
        marker = re.match(r"^\s*(`{3,}|~{3,})", line)
        if fence:
            if line.strip().startswith(fence) and set(line.strip()) == {fence[0]}:
                fence = ""
        elif marker:
            fence = marker[1]
        else:
            yield number, line


def check_pnp_hierarchy(path: Path) -> None:
    parents = {}
    obligation_column = False
    for number, line in prose(path):
        heading = re.match(r"^(#{1,6})\s+(.+)", line)
        cell = re.match(r"^\s*\|\s*([^|]+)\|", line)
        bullet = re.match(r"^\s*(?:[-*+]|\d+[.)])\s+(.+)", line)
        if not cell:
            obligation_column = False
        if heading:
            level = len(heading[1])
            parents = {n: t for n, t in parents.items() if n < level}
            label = heading[2]
        elif cell or bullet:
            label = (cell or bullet)[1]
        else:
            continue
        label = re.sub(r"\[([^]]+)\]\([^)]*\)", r"\1", label)
        title = re.sub(r"[\s*$\x60{}]|\\(?:mathrm|mathbf)\b", "", label)
        if cell and title in {"证明义务", "母命题", "一级母题"}:
            obligation_column = True
        if "3-SAT" in title and "二型G-PDE" in title:
            named = "P=NP" in title
            scoped = named or any("P=NP" in t for t in parents.values())
            process = "证明尝试" in title or "证明过程" in title
            standalone = (bool(cell) and obligation_column) or "证明义务" in title
            listed_under_obligations = any("证明义务" in t for t in parents.values())
            if (standalone and not named) or (not scoped and (process or listed_under_obligations)):
                raise ValueError(f"{path.relative_to(ROOT)}:{number} 3-SAT derivations belong to P=NP.")
        if heading:
            parents[level] = title

@cache
def anchors(path: Path) -> set[str]:
    found = set()
    repeats = Counter()
    for _, line in prose(path):
        found.update(re.findall(r'<a\s+(?:id|name)="([^"]+)"', line))
        heading = re.match(r"^#{1,6}\s+(.+)", line)
        if heading:
            title = re.sub(r"\[([^]]+)\]\([^)]*\)", r"\1", heading[1]).strip().lower()
            slug = "".join(c for c in title if c in " -_" or unicodedata.category(c)[0] in "LNM").replace(" ", "-")
            found.add(f"{slug}-{repeats[slug]}" if repeats[slug] else slug)
            repeats[slug] += 1
    return found


def check_article(path: Path) -> None:
    rows = lines(path)
    data = path.read_bytes()
    title = re.fullmatch(r"\d{13}_(.+)\.md", path.name)
    sections = [row for row in rows if row.startswith("## ") and row != "## 摘要"]
    metadata = [r"- 作者：.+", r"- 日期：\d{4}-\d{2}-\d{2}", r"- 版本：v\d+\.\d+\.\d+"]
    if not (title and rows[0] == "# " + title[1] and sum(s.startswith("# ") for s in rows) == 1
            and data.startswith(b"# ") and b"\r" not in data and data.endswith(b"\n")
            and all(s == s.rstrip() for s in rows)
            and all(re.fullmatch(pattern, row) for pattern, row in zip(metadata, rows[2:5], strict=True))
            and rows[6] == "## 摘要" and sections
            and all(s.startswith(f"## {i}. ") for i, s in enumerate(sections, 1))
            and rows.count("$$") % 2 == 0 and "**许可声明 (License)**" in rows):
        raise ValueError(f"Research article format: {path.relative_to(ROOT)}")


def check_semantic_vocabulary(path: Path) -> None:
    """拒绝把不同证明层级混为一谈的歧义见证表述。"""
    for number, line in prose(path):
        for phrase in BANNED_PHRASING:
            if phrase in line:
                raise ValueError(f"{path.relative_to(ROOT)}:{number} ambiguous witness phrasing: {phrase}")


def check_layered_documentation() -> int:
    """检查 45 项研究对象已经进入证据索引，且入口文档指向同一来源。"""
    mapping = read_json(ROOT / "GAlgebraPlus" / "proof-map.json")
    layered = check_layered_status(mapping)
    index = "\n".join(lines(ROOT / "GAlgebraPlus" / "proof-index.md"))
    if "## 研究对象证据索引" not in index or '<a id="分层证明状态"></a>' not in index:
        raise ValueError("proof-index.md: missing layered status section")
    for number in range(1, 45):
        if f'<a id="layer-{number:02d}"></a>' not in index:
            raise ValueError(f"proof-index.md: missing layered anchor {number:02d}")
    if '<a id="layer-pnp"></a>' not in index:
        raise ValueError("proof-index.md: missing PNP layered anchor")
    agents = "\n".join(line for _, line in prose(ROOT / "AGENTS.md"))
    if f"**{LAYER_PRINCIPLE}**" not in agents:
        raise ValueError("AGENTS.md: missing layered proof semantics")
    for path, relative in ((ROOT / "README.md", "GAlgebraPlus/proof-index.md#研究对象证据索引"),
                           (ROOT / "GAlgebraPlus/README.md", "proof-index.md#研究对象证据索引")):
        body = "\n".join(line for _, line in prose(path))
        if relative not in body:
            raise ValueError(f"{path.relative_to(ROOT)}: missing link to the layered status table")
    return len(layered)


def check_mapping_totals(path: Path, mapping: list[dict]) -> None:
    subjects = sum("mother" in row for row in mapping)
    supplements = sum("supplements" in row for row in mapping)
    other = len(mapping) - subjects - supplements
    rows = lines(path)
    summary = next((row for row in rows if row.startswith("按映射文件逐条计数")), "")
    if [int(n) for n in re.findall(r"\d+", summary)[:4]] != [subjects, supplements, other, len(mapping)]:
        raise ValueError(f"{path.name}: mapping totals differ from proof-map.json")

    index = "../../GAlgebraPlus/proof-index.md#"
    expected = Counter(index + "proof-" + row["label"].replace(":", "-")
                       for row in mapping if row.get("proof_for") == "PNP")
    expected[index + "pnp"] = sum(row.get("project_obligation", {}).get("id") == "PNP" for row in mapping)
    start = next(i for i, row in enumerate(rows) if row.startswith("| 其余映射的来源 |"))
    covered = Counter()
    total = 0
    for row in rows[start + 2:]:
        if not row.startswith("|"):
            break
        label, count, evidence = (cell.strip() for cell in row.strip("|").split(" | "))
        total += int(count)
        if "$P=NP$" in label:
            links = [m[1] or m[2] for m in LINK.finditer(evidence)]
            if len(links) != int(count):
                raise ValueError(f"{path.name}: incorrect mapping count for {label}")
            covered.update(links)
    if total != other or covered != expected:
        raise ValueError(f"{path.name}: mapping inventory or P=NP derivations differ from proof-map.json")


def evidence_kind(legacy: str) -> str:
    """Translate the result labels used in the dated obligation article."""
    return {"原问已答": "原题结论", "原问已答（反例）": "反例"}.get(legacy, legacy.removesuffix("已证"))


def check_obligation_article(path: Path) -> None:
    mapping = read_json(ROOT / "GAlgebraPlus/proof-map.json")
    check_mapping_totals(path, mapping)
    derivations = sum(item.get("proof_for") == "PNP" for item in mapping)
    counts = (
        (ROOT / "LEAN_BUILD_REPORT.md", r"当前登记为 1 项待证母命题、(\d+) 条所属推导"),
        (ROOT / "GAlgebraPlus/proof-index.md", r"本项的 (\d+) 条中间推导"),
        (path, r"(\d+) 条中间推导都以 \x60proof_for:"),
    )
    for document, pattern in counts:
        matches = re.findall(pattern, "\n".join(lines(document)))
        if matches != [str(derivations)]:
            raise ValueError(f"{document.relative_to(ROOT)}: PNP count differs from proof-map.json")
    families = dict(research_families(mapping))
    subjects = {r["mother"]: r for r in mapping if "mother" in r}
    supplements = defaultdict(list)
    for row in mapping:
        if "supplements" in row:
            supplements[row["supplements"]].append(row)

    index = "../../GAlgebraPlus/proof-index.md#"
    seen = {}
    family = None
    for number, line in prose(path):
        if line.startswith("#"):
            heading = re.fullmatch(r"### \d+\.\d+ (.+)", line)
            family = heading[1] if heading and heading[1] in families else None
            if family:
                if family in seen:
                    raise ValueError(f"{path.name}:{number}: repeated research family {family}")
                seen[family] = []
        elif family and line.startswith("| ["):
            cells = [s.strip() for s in line.strip("|").split(" | ")]
            topic = re.match(r"\[(\d+) ", cells[0])
            if not topic or int(topic[1]) not in families[family] or len(cells) != 5:
                raise ValueError(f"{path.name}:{number}: invalid subject row in {family}")
            n = int(topic[1])
            main = subjects[n]
            expected = [index + "proof-" + r["label"].replace(":", "-") for r in [main, *supplements[n]]]
            if event := main.get("intrinsic_readback"):
                expected.append(f"{index}event-{n:02}")
                if f"[{event['type']} 型事件]({expected[-1]})" not in cells[4]:
                    raise ValueError(f"{path.name}:{number}: incorrect event type for subject {n}")
            urls = [m[1] or m[2] for m in LINK.finditer(cells[4])]
            if (cells[0] != f"[{n} {main['subject']}]({index}fos-{n:02})" or evidence_kind(cells[1]) != main["acceptance"]
                    or not all(cells[2:4]) or urls[:1] != expected[:1] or Counter(urls) != Counter(expected)):
                raise ValueError(f"{path.name}:{number}: evidence or acceptance differs for subject {n}")
            seen[family].append(n)
    if list(seen.items()) != [(family, list(ids)) for family, ids in families.items()]:
        raise ValueError(f"{path.name}: subject coverage differs from the eight registered research families")
    print(f"{len(subjects)} subject evidence chains, {sum(map(len, supplements.values()))} supplementary "
          f"theorem links and {sum('intrinsic_readback' in r for r in subjects.values())} event links verified.")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fingerprints", action="store_true", help="Print the document audit inputs and SHA-256 values.")
    parser.add_argument("--check-archive", action="store_true", help="Compare document audit inputs to the current evidence-index manifest.")
    args = parser.parse_args()
    names = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md"], cwd=ROOT,
    ).decode("utf-8").split("\0")
    documents = sorted({ROOT / n for n in names if n and not n.startswith("audit/baselines/") and (ROOT / n).is_file()})
    problems = []
    link_count = 0
    article_count = 0
    for path in documents:
        check_pnp_hierarchy(path)
        check_semantic_vocabulary(path)
        if path.parent == ROOT / "src/markdown":
            check_article(path)
            article_count += 1
        for number, line in prose(path):
            for match in LINK.finditer(line):
                uri = urlsplit(match[1] or match[2])
                if uri.scheme or uri.netloc:
                    continue
                target = (path.parent / unquote(uri.path)).resolve() if uri.path else path
                fragment = unquote(uri.fragment)
                link_count += 1
                valid = target.exists()
                if valid and (span := LINE_RANGE.fullmatch(fragment)):
                    valid = target.is_file() and 1 <= int(span[1]) <= int(span[2] or span[1]) <= len(lines(target))
                elif valid and fragment and target.suffix == ".md":
                    valid = fragment in anchors(target)
                if not valid:
                    problems.append(f"{path.relative_to(ROOT)}:{number}  {match[1] or match[2]}")
    if problems:
        raise SystemExit("\n".join(problems))
    audits = [path for path in documents if path.parent == ROOT / "src/markdown" and path.name.startswith("1795704572379_")]
    if len(audits) != 1:
        raise SystemExit("Expected exactly one repository-wide proof obligation article.")
    check_obligation_article(audits[0])
    layered_count = check_layered_documentation()
    notice = f"**{READBACK_PRINCIPLE}**"
    for path in (ROOT / "README.md", ROOT / "GAlgebraPlus/README.md", ROOT / "AGENTS.md", audits[0]):
        if path in (ROOT / "AGENTS.md", audits[0]) and not any(notice in line for _, line in prose(path)):
            raise SystemExit(f"Missing emphasized classical readback rule in {path.relative_to(ROOT)}.")
        if not any("proof-index.md#pnp)" in line for _, line in prose(path)):
            raise SystemExit(f"Missing the single P=NP parent record in {path.relative_to(ROOT)}.")
    print(f"{len(documents)} active Markdown documents, {link_count} local links and "
          f"{article_count} research article formats verified; {layered_count} research object records linked.")
    if args.fingerprints or args.check_archive:
        inputs = sorted([*documents, Path(__file__).resolve()], key=lambda p: p.relative_to(ROOT).as_posix())
        manifest = [f"DOC {sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}" for p in inputs]
        if args.check_archive:
            archived = [s for s in lines(ROOT / "audit/evidence-index.sha256") if s.startswith("DOC ")]
            if archived != manifest:
                raise SystemExit("Document audit fingerprints differ from audit/evidence-index.sha256.")
            print(f"{len(inputs)} document audit fingerprints match the archive.")
        if args.fingerprints:
            print("\n".join(manifest))


if __name__ == "__main__":
    main()

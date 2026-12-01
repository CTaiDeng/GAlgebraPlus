"""Check navigation in the active Markdown documents and the research article format."""
import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import unicodedata
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LINK = re.compile(r"\]\((?:<([^>\n]+)>|((?:\\.|[^()\s]|\([^()\s]*\))+))\)")
LINE_RANGE = re.compile(r"L(\d+)(?:-L?(\d+))?")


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


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fingerprints", action="store_true", help="Print the document audit inputs and SHA-256 values.")
    parser.add_argument("--check-archive", action="store_true", help="Compare document audit inputs to the published evidence.")
    args = parser.parse_args()
    names = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "*.md"], cwd=ROOT,
    ).decode("utf-8").split("\0")
    documents = sorted({ROOT / n for n in names if n and not n.startswith("audit/baselines/") and (ROOT / n).is_file()})
    problems = []
    link_count = 0
    article_count = 0
    for path in documents:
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
    print(f"{len(documents)} active Markdown documents, {link_count} local links and "
          f"{article_count} research article formats verified.")
    if args.fingerprints or args.check_archive:
        inputs = sorted([*documents, Path(__file__).resolve()], key=lambda p: p.relative_to(ROOT).as_posix())
        manifest = [f"DOC {sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT).as_posix()}" for p in inputs]
        if args.check_archive:
            archived = [s for s in lines(ROOT / "LEAN_BUILD_EVIDENCE.txt") if s.startswith("DOC ")]
            if archived != manifest:
                raise SystemExit("Document audit fingerprints differ from LEAN_BUILD_EVIDENCE.txt.")
            print(f"{len(inputs)} document audit fingerprints match the archive.")
        if args.fingerprints:
            print("\n".join(manifest))


if __name__ == "__main__":
    main()

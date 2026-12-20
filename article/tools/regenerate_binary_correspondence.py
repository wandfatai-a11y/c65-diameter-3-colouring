"""Synchronize L14, G05 and G06 status cells with the authoritative LaTeX."""
from argparse import ArgumentParser
from pathlib import Path
import re

LEMMAS = ("L14", "G05", "G06")
SCOPE_MARKER = r"\emph{Certification scope.}"
START = "<!-- LEMAS:INICIO"
END = "<!-- LEMAS:FIM -->"
START_LEMMA = re.compile(r"\\begin\{lemL\}\[(\w+) --- ")


def enclosed_group(text, start):
    """Read one balanced TeX brace group, ignoring escaped braces."""
    if text[start] != "{":
        raise ValueError("Expected braced LaTeX argument")
    depth = 1
    i = start + 1
    while i < len(text):
        if text[i] == "\\" and text[i + 1:i + 2] in {"{", "}"}:
            i += 2
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1:i]
        i += 1
    raise ValueError("Unclosed LaTeX argument")


def markdown(text):
    """Translate the small inline TeX vocabulary of the certification notes."""
    rules = {
        "emph": "*",
        "textbf": "**",
        "code": "`",
        "texttt": "`",
    }
    for command, delimiter in rules.items():
        pattern = rf"\\{command}\{{([^{{}}]+)\}}"
        text = re.sub(pattern, lambda m: delimiter + m[1] + delimiter, text)
    text = re.sub(r"Appendix~\\ref\{(sec:binary-appendix)\}", r"[the binary appendix](article/ARTICLE.md#\1)", text)
    text = re.sub(r"\\(?:auto)?ref\{([^{}]+)\}", r"[binary appendix](article/ARTICLE.md#\1)", text)
    text = text.replace("~", " ").replace(r"\&", "&")
    result = " ".join(text.split())
    if not result or any(char in result for char in r"\{}|"):
        raise ValueError(f"Unsupported certification note: {result}")
    for expected in ("Priced RAM", "Binary simulation", "Full binary Lean certification"):
        if expected not in result:
            raise ValueError(f"Missing explicit status {expected}: {result}")
    return result


def derive(tex):
    starts = list(START_LEMMA.finditer(tex))
    statuses = {}
    for i, lemma in enumerate(starts):
        name = lemma[1]
        if name not in LEMMAS:
            continue
        stop = starts[i + 1].start() if i + 1 < len(starts) else len(tex)
        chunk = tex[lemma.end():stop]
        prefix = r"\leanpartial"
        annotation = chunk.index(prefix) + len(prefix)
        body = enclosed_group(chunk, annotation)
        if body.count(SCOPE_MARKER) != 1:
            raise ValueError(f"{name}: expected one explicit certification-scope marker")
        statuses[name] = markdown(body.split(SCOPE_MARKER, 1)[1])
    if tuple(statuses) != LEMMAS:
        raise ValueError(f"Unexpected lemma coverage: {list(statuses)}")
    return statuses


def regenerate(doc, statuses):
    start = doc.index(START)
    stop = doc.index(END, start)
    table = doc[start:stop]
    for name, status in statuses.items():
        pattern = rf"^(\| {name} \|[^\r\n]*\| )[^|\r\n]+( \|)$"
        table, count = re.subn(pattern, lambda m: m[1] + status + m[2], table, flags=re.M)
        if count != 1:
            raise ValueError(f"{name}: expected one Markdown row, found {count}")
    return doc[:start] + table + doc[stop:]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True, help="Root of the publication checkout")
    parser.add_argument("--check", action="store_true", help="Validate the staged table without writing")
    args = parser.parse_args()
    article = args.root / "article/C65_REVISED_20.tex"
    correspondence = args.root / "CORRESPONDENCE.md"
    tex = article.read_text(encoding="utf-8")
    before = correspondence.read_bytes().decode("utf-8")
    after = regenerate(before, derive(tex))
    if args.check and after != before:
        parser.error("The three binary-status cells differ from their authoritative LaTeX notes")
    if after != before:
        correspondence.write_bytes(after.encode("utf-8"))
    print("L14, G05 and G06 match their LaTeX certification scope notes.")


if __name__ == "__main__":
    main()

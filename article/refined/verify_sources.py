"""Verify the independent article bundle and a completed LaTeX build."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
PRESERVED = {
    "C65_BODY.tex": "065901e00e2f61cd106389538f3d4e62014c4b23a6591ae3c30cc8b6f1fe07a6",
    "C65_APPENDIX_A.tex": "03f44cc304b13ddf58da0da1ee432976a1b96d1118cb162dc4086b980d2ac96f",
    "C65_APPENDIX_B.tex": "13c2842d2881ac7258cd411ee1b1763fa145374c81b7c2ceedafcbba36cfbc63",
    "C65_ROUTE.tex": "65e0de7e6a8cbb027300beba958899a7947f674a122d3a9bf40d663d9a277aa9",
    "references.bib": "94968bdb86e27c08296e75a53f795c4bca1a57fd17392752546fb68a589f0778",
}
EVENT = re.compile(r"WG\s*2027|socg-lipics|anonymous|affiliation declared", re.I)


def verify_manifest():
    manifest = ROOT / "MANIFESTO.sha256"
    checked = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = ROOT / name
        if path.resolve().parent != ROOT or name in checked:
            raise ValueError(f"Invalid manifest entry: {name}")
        actual = sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"Hash mismatch: {name}")
        checked[name] = actual
    if not checked.keys() >= PRESERVED.keys():
        raise ValueError("Mathematical source files missing from manifest")
    for name, expected in PRESERVED.items():
        if checked[name] != expected:
            raise ValueError(f"Mathematical source changed: {name}")
    for name in checked:
        if name.endswith((".tex", ".md", ".bib")) and EVENT.search(
                (ROOT / name).read_text(encoding="utf-8")):
            raise ValueError(f"Editorial event marker: {name}")
    for name in ("C65_RESEARCH_ARTICLE.tex", "C65_RESEARCH_ARTICLE.md"):
        if "Independent Researcher" not in (ROOT / name).read_text(encoding="utf-8"):
            raise ValueError(f"Authorship designation missing: {name}")
    if "10.4230/LIPIcs.WG.2026.19" not in (ROOT / "references.bib").read_text(encoding="utf-8"):
        raise ValueError("Missing bibliography entry for Groenland, Koerts and Spirkl")
    print(f"{len(checked)} bundle hashes verified; five preserved mathematical inputs matched.")


def verify_build(log_path):
    content = log_path.read_text(encoding="utf-8", errors="replace")
    if re.search(r"(?im)^!|LaTeX Warning: (?:Reference|Citation)|undefined references|Overfull \\[hv]box", content):
        raise ValueError(f"Build log has unresolved references or a layout error: {log_path}")
    pdf_path = log_path.with_suffix(".pdf")
    if not pdf_path.read_bytes().startswith(b"%PDF-"):
        raise ValueError("Missing compiled PDF")
    print("Compiled PDF found; final log has resolved references and no overfull boxes.")


def main():
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--manifest-only", action="store_true")
    mode.add_argument("--build-log", type=Path)
    args = parser.parse_args()
    if args.manifest_only:
        verify_manifest()
    else:
        verify_build(args.build_log)


if __name__ == "__main__":
    main()

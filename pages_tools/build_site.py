"""Stage the static article page and check bibliographic and PDF integrity."""
import argparse
from hashlib import sha256
from html.parser import HTMLParser
import json
from pathlib import Path
import shutil
from urllib.parse import urlsplit
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parents[1]
BASE = "https://wandfatai-a11y.github.io/c65-diameter-3-colouring/"
PDF = "C65_RESEARCH_ARTICLE.pdf"
TITLE = "List 3-Colouring at Diameter Three via Persistent Weighted Routes"
HEADING = "A Subexponential Algorithm for List 3-Colouring on Graphs of Diameter at Most Three"
AUTHOR = "Wandson Figueira de Ataide"
SOFTWARE_DOI = "https://doi.org/10.5281/zenodo.25462747"
PREPRINT_DOI = "10.5281/zenodo.25797329"
PREPRINT_VERSION = "1.1"
DATE = "2026-12-30"
PDF_HASH = "4b16b170909773774f13bd1c3f923da47a9f7da8889ad7abc7fb41e4ed0cc57e"
SITE_FILES = (".nojekyll", "index.html", "style.css", "references.bib", "robots.txt", "sitemap.xml")


class ArticleParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta = {}
        self.ids = set()
        self.links = []
        self.canonical = []
        self.structured_data = []
        self.headings = []
        self.in_h1 = False
        self.in_json = False

    def handle_starttag(self, tag, values):
        attrs = dict(values)
        if identifier := attrs.get("id"):
            assert identifier not in self.ids, (tag, identifier)
            self.ids.add(identifier)
        assert tag not in {"iframe", "form"}, tag
        if tag == "h1":
            self.in_h1 = True
        if tag == "meta" and (key := attrs.get("name") or attrs.get("property")):
            assert key not in self.meta, key
            self.meta[key] = attrs["content"]
        if tag == "link" and attrs.get("rel") == "canonical":
            self.canonical.append(attrs["href"])
        if tag == "a":
            self.links.append(attrs["href"])
        if tag == "script":
            assert attrs.get("type") == "application/ld+json" and "src" not in attrs
            self.in_json = True

    def handle_endtag(self, tag):
        if tag == "h1":
            self.in_h1 = False
        if tag == "script":
            self.in_json = False

    def handle_data(self, text):
        if self.in_h1:
            self.headings.append(text)
        if self.in_json:
            self.structured_data.append(json.loads(text))


def verify(html_path):
    html = html_path.read_text(encoding="utf-8")
    page = ArticleParser()
    page.feed(html)
    assert page.canonical == [BASE]
    assert page.headings == [HEADING]
    expected = {
        "citation_title": TITLE,
        "citation_author": AUTHOR,
        "citation_publication_date": DATE.replace("-", "/"),
        "citation_doi": PREPRINT_DOI,
        "citation_pdf_url": BASE + PDF,
        "citation_abstract_html_url": BASE,
        "citation_language": "en",
        "DC.date": DATE,
        "DC.identifier": "https://doi.org/" + PREPRINT_DOI,
        "DC.rights": "https://creativecommons.org/licenses/by/4.0/",
        "DC.relation": SOFTWARE_DOI,
        "og:url": BASE,
        "og:title": TITLE,
        "article:published_time": DATE,
    }
    for key, value in expected.items():
        assert page.meta.get(key) == value, key
    for invalid in ("citation_journal_title", "citation_conference_title"):
        assert invalid not in page.meta, invalid
    for robot in ("robots", "googlebot"):
        assert "noindex" not in page.meta.get(robot, "").lower()
    assert len(page.structured_data) == 1
    data = page.structured_data[0]
    assert data["@type"] == "ScholarlyArticle"
    assert data["headline"] == TITLE and data["author"]["name"] == AUTHOR
    assert data["datePublished"] == DATE
    assert data["version"] == PREPRINT_VERSION
    assert data["identifier"] == {"@type": "PropertyValue", "propertyID": "DOI", "value": PREPRINT_DOI}
    assert data["sameAs"] == "https://doi.org/" + PREPRINT_DOI
    assert data["license"] == "https://creativecommons.org/licenses/by/4.0/"
    assert data["isBasedOn"]["softwareVersion"] == "1.1.0"
    assert data["isBasedOn"]["identifier"] == "10.5281/zenodo.25462747"
    assert data["isBasedOn"]["url"] == SOFTWARE_DOI
    assert data["encoding"]["contentUrl"] == BASE + PDF
    assert data["encoding"]["encodingFormat"] == "application/pdf"
    assert data["abstract"] == page.meta["DC.description"]
    assert len(data["abstract"].split()) > 120
    assert len(data["citation"]) == 7
    assert PDF in page.links and "references.bib" in page.links
    for href in page.links:
        parts = urlsplit(href)
        if not parts.netloc:
            assert not parts.path or (html_path.parent / parts.path).is_file(), href
            assert not parts.fragment or parts.fragment in page.ids, href
        else:
            assert parts.scheme == "https", href
    sitemap = ElementTree.parse(html_path.parent / "sitemap.xml")
    assert [n.text for n in sitemap.findall(".//{http://www.sitemaps.org/schemas/sitemap/0.9}loc")] == [BASE, BASE + PDF]
    robots = (html_path.parent / "robots.txt").read_text(encoding="ascii")
    assert f"Sitemap: {BASE}sitemap.xml" in robots and "disallow" not in robots.lower()
    print(f"Bibliographic metadata, one canonical URL, sitemap, robots and {len(page.links)} links checked.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    target = parser.parse_args().out.resolve()
    if ROOT == target or ROOT in target.parents:
        raise ValueError("Stage outside the repository to preserve the root manifest.")
    target.mkdir(parents=True, exist_ok=True)
    source_pdf = ROOT / "article" / "didactic-2026-12-30" / "C65_PREPRINT_FINAL_EN.pdf"
    data = source_pdf.read_bytes()
    assert sha256(data).hexdigest() == PDF_HASH and data.startswith(b"%PDF-")
    for name in SITE_FILES:
        shutil.copyfile(ROOT / "docs" / name, target / name)
    shutil.copyfile(source_pdf, target / PDF)
    assert (target / PDF).read_bytes() == data
    verify(target / "index.html")
    print(f"Preprint v1.1 PDF copied byte for byte (SHA-256 {PDF_HASH}).")


if __name__ == "__main__":
    main()

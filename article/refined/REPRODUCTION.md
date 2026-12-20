# Reproduce the independent C65 article

Wandson Figueira de Ataide, Independent Researcher.

The [LaTeX entry point](C65_RESEARCH_ARTICLE.tex) imports the common body, route figure, two complete appendices and bibliography. [Markdown](C65_RESEARCH_ARTICLE.md) is a web rendering of the same source. A standard TeX Live distribution must supply Latin Modern, the standard AMS packages, geometry, hyperref, microtype, xurl, booktabs, fvextra, the plainurl BibTeX style and latexmk.

Verify the supplied files before compiling. From an extracted copy of this directory, run

```sh
python3 verify_sources.py --manifest-only
latexmk -pdf -interaction=nonstopmode -halt-on-error C65_RESEARCH_ARTICLE.tex
python3 verify_sources.py --build-log C65_RESEARCH_ARTICLE.log
```

Alternatively, compile with `tectonic --keep-intermediates --keep-logs C65_RESEARCH_ARTICLE.tex`. The first Tectonic build may access its default TeX bundle. Compilers can produce different PDF bytes and pagination. The manifest checks the supplied artifact before a rebuild.

Regenerate the web rendering after compilation with Pandoc 3.6.4.

```sh
python3 render_markdown.py C65_RESEARCH_ARTICLE.tex C65_RESEARCH_ARTICLE.md \
  --pandoc "$(command -v pandoc)" --aux C65_RESEARCH_ARTICLE.aux
```

The diagram image is a crop of Figure 1 in the published PDF. Its editable source is `C65_ROUTE.tex`.

The [separately archived technical edition](https://doi.org/10.5281/zenodo.25462747) and the [v1.1.0 release](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/releases/tag/v1.1.0) provide the Lean code and formal reproduction instructions. The three time theorems are verified in Lean's explicit priced RAM model. Appendix B contains the mathematical proof of the binary multitape simulation. Certification of that entire binary refinement in Lean remains open. Article content is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The two reproduction scripts are covered by the repository's [Apache 2.0 licence](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/main/LICENSE).

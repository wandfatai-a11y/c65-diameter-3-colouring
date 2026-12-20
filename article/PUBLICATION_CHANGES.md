# Changes to the GitHub publication

- Corrected the connectivity argument in Lemma 1 of the standalone and integrated appendices. The proof now separates $v=0,1$ from $v\ge2$, derives connectivity from all-pairs walks and counts the physical witnesses for a spanning tree, including in the strong shadow.
- Integrated the full five-lemma conventional multitape proof into the authoritative LaTeX article and regenerated its PDF and Markdown. The standalone English appendix remains available in LaTeX, Markdown and PDF.
- Updated the statuses of L14, G05 and G06. Their priced RAM theorems remain formally verified in Lean, their binary simulations have a conventional mathematical proof, and their full binary Lean certification is pending.
- Preserved the Lean source and theorem statements, dependency pins, author and licence files, existing releases, historical branch and reproduction records. The previous article remains at [the original commit](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/tree/9018388031c8be726195937ab9dfe7c0681d4da1/article).
- The [v1.1.0 version DOI 10.5281/zenodo.25462747](https://doi.org/10.5281/zenodo.25462747) identifies the software deposit of 20 December 2026 containing the revised article, both forms of the appendix and the preserved rounds 23–26 extension. The [concept DOI 10.5281/zenodo.25268876](https://doi.org/10.5281/zenodo.25268876) tracks the lineage. The [historical v1.0.1 DOI 10.5281/zenodo.25268877](https://doi.org/10.5281/zenodo.25268877) still identifies the earlier deposit.

The GitHub Markdown can be regenerated from the article source and the auxiliary
file from a complete LaTeX build. Use Pandoc 3.6.4 and run from the repository root.

~~~sh
python article/tools/render_article_markdown.py article/C65_REVISED_20.tex article/ARTICLE.md --pandoc /path/to/pandoc --aux /path/to/C65_REVISED_20.aux
python article/tools/regenerate_binary_correspondence.py --root . --check
~~~

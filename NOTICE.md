# Notice

Copyright 2026 Wandson Figueira de Ataide.

This repository publishes the work under the licences stated in `LICENSE`
(Apache 2.0, for the Lean sources and scripts) and `article/LICENSE`
(CC BY 4.0, for the prose and LaTeX). It makes no claim of scientific priority
and has not been peer reviewed. Imported third-party packages remain subject to
their own licences and are referenced by pinned official repositories, not
bundled as private copies.

The Lean sources are byte-for-byte those of the original development **except for a
mechanical, token-level rename of the namespace and library from `PNPLean` to
`SmallDiameterColoring`**, which also renamed the library directory and the
package name in `lakefile.toml` and `lake-manifest.json`. After that rename the
dependency closure was rebuilt from an empty own build cache, and the
axiom audit, which then covered 3,194 theorems in 468 modules, was repeated and
compared theorem by theorem with its pre-rename result: every axiom set was
unchanged. A further 130 modules (rounds 21 and 22) were added afterwards with
the same substitution; they were audited only under the new name. The hash
manifests in `SHA256SUMS.txt` and `verification/SOURCE_MANIFEST.json` were
regenerated for the renamed bytes, so they do not match the pre-rename baseline
digests recorded in `verification/`.

The English article was rewritten for this package from an earlier manuscript,
whose lemma numbering it keeps. The immutable internal
archive retains the original articles, histories and evidence. Personal
filesystem paths, private session logs, agent transcripts, caches and unrelated
source modules are excluded here.


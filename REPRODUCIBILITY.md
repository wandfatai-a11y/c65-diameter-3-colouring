# Independent reproduction

Requirements: Python3, Git, Lean4.19.0 and the compatible Lake executable; Mathlib and the eight other packages at the Git revisions in `lake-manifest.json`. No paid API is used. The scripts do not install dependencies or change the permanent PATH.

First verify the archive contents, before creating generated outputs:

```sh
python3 scripts/verify_integrity.py
```

With the pinned toolchain on the process PATH and dependencies available to Lake, run:

```sh
python3 scripts/verify.py
```

To use an already isolated toolchain directory and official package checkout snapshot, specify both explicitly:

```sh
python3 scripts/verify.py --bin PATH_TO_LEAN_BIN --packages PATH_TO_PINNED_PACKAGES
```

The optional package path is copied into the local cache with hard-link/copy fallback; no dependency is downloaded by the verifier. Without that option Lake uses the repository's existing `.lake/packages`. Future CI preparation may retrieve the official dependencies and caches; those commands are confined to the CI configuration and are not claimed to have run here.

The verifier checks the toolchain, nine actual dependency commits, all preserved source hashes and proof-bypass tokens. It builds the three main targets, prints their literal statements and repeats all 6,567 individual axiom queries, demanding exact name coverage, the three-axiom allowlist, and the presence of all three main theorems in the audit. It logs commands and complete outputs in `verification/generated/`, outside the frozen manifest. Build failures stop a successful classification; they must not be reported as verification.

For an own-source clean reproduction, use a fresh extraction with no own `.lake/build` cache, supplying only the pinned dependency checkouts/caches. The baseline Windows verification began with an empty own cache and resumed the same tree transparently after an interruption. A fresh Linux execution has since been performed: run 49694093296, from a clean clone, reported `own_cache_absent_at_start: true` and `verification_passed: true`.

The workflow `.github/workflows/lean.yml` has been executed: run [49694093296](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/runs/49694093296), conclusion `success`, 72 minutes on `ubuntu-24.04`. That workflow now runs on a push only when a Lean source, a script, a pinned revision or the audit's expected set changes, since no other file can alter a proof; `.github/workflows/integrity.yml` re-hashes the whole package on every push. The LaTeX source is optional for Lean reproduction.  The workflow `.github/workflows/article.yml` compiles `article/C65_REVISED_20.tex` with a minimal TeX Live, fails on any LaTeX error or unresolved reference, and uploads the PDF and the log as a build artefact. `article/ARTICLE.md` is generated from the same `.tex` and must not be edited by hand.

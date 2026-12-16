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

The verifier checks the toolchain, nine actual dependency commits, all preserved source hashes and proof-bypass tokens. It builds the main target, prints its literal statement and repeats all individual axiom queries, demanding exact name coverage and the three-axiom allowlist. It logs commands and complete outputs in `verification/generated/`, outside the frozen manifest. Build failures stop a successful classification; they must not be reported as verification.

For an own-source clean reproduction, use a fresh extraction with no own `.lake/build` cache, supplying only the pinned dependency checkouts/caches. The baseline Windows verification began with an empty own cache and resumed the same tree transparently after an interruption. This does not imply that this smaller package has already passed a fresh Linux execution.

The workflow `.github/workflows/lean.yml` is a Linux CI proposal; no remote run or publication is initiated by preparing the archive. A run should retain generated logs for review. The LaTeX source is optional for Lean reproduction and has not been converted to PDF in this preparation.

# Dependency provenance

Lean is fixed by `lean-toolchain` to `leanprover/lean4:v4.19.0` (compiler commit `6caaee842e94`). Mathlib is fixed to `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The complete nine-package Git revisions and official URLs are preserved in `lake-manifest.json`; the verifier checks each checkout's actual HEAD against that manifest.

Dependency source trees, compiled caches, executable toolchains, unrelated private logs and internal manuscript archives are not redistributed here. Use the existing official compatible dependencies or fetch those exact official revisions during a future reproduction. No new dependencies were installed while this publication candidate was prepared.

The Linux workflow pins `actions/checkout` to `11bd71901bbe5b1630ceea73d27597364c9af683` (v4.2.2) and `leanprover/lean-action` to `50fcf42d2e460296f1a34b402e990d1b24f8b596` (v1.6.0). It disables optional external checkers and runs this package's own axiom audit. It is configuration, not an already executed CI result.

Official provenance: [Lean4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0), [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), [checkout revision](https://github.com/actions/checkout/commit/11bd71901bbe5b1630ceea73d27597364c9af683), [Lean action revision](https://github.com/leanprover/lean-action/commit/50fcf42d2e460296f1a34b402e990d1b24f8b596).

# List 3-Colouring of diameter-3 graphs in 2^O(√(n log n)), with a Lean 4 RAM proof
[![Preprint v1.1](https://zenodo.org/badge/DOI/10.5281/zenodo.25797329.svg)](https://doi.org/10.5281/zenodo.25797329)
[![Software v1.1.0](https://zenodo.org/badge/DOI/10.5281/zenodo.25462747.svg)](https://doi.org/10.5281/zenodo.25462747)

## Latest preprint — version 1.1 (30 December 2026)

**[List 3-Colouring at Diameter Three via Persistent Weighted Routes](https://doi.org/10.5281/zenodo.25797329)** — Wandson Figueira de Ataide, Independent Researcher. Open-access preprint, version 1.1 (CC BY 4.0).

- [Final English preprint (41 pages)](article/didactic-2026-12-30/C65_PREPRINT_FINAL_EN.pdf)
- [Final Brazilian Portuguese article (36 pages)](article/didactic-2026-12-30/C65_ARTIGO_FINAL_PT_BR.pdf)
- [Scientific page, abstract and citation](https://wandfatai-a11y.github.io/c65-diameter-3-colouring/)
- [Zenodo version 1.1 and citation](https://doi.org/10.5281/zenodo.25797329)
- [Preprint concept DOI — all versions](https://doi.org/10.5281/zenodo.25732354)

This didactic revision expands the technical overview, separates the mathematical exposition from the Lean certification details, adds explanatory examples and clarifies the accounting of the macrophase and its cost. Three AI-assisted reading assessments were followed by localized editorial corrections. The mathematical result, theorem statements and Lean source code are unchanged. Generative AI assisted the investigation, formalization, drafting, translation and editorial audits. The work has not undergone independent human academic peer review.

The previous preprint and software archive are retained. The clean Lean verification evidence below documents the earlier checked source commit; this editorial update is not a new Lean recompilation or peer review. Full Lean certification of the concrete binary controller remains pending.

## Audited preprint — 28 December 2026

**[List 3-Colouring at Diameter Three via Persistent Weighted Routes](https://doi.org/10.5281/zenodo.25732355)** — Wandson Figueira de Ataide, Independent Researcher. Open-access preprint, version 1.0, published on Zenodo under CC BY 4.0. The prior software archive remains available at [10.5281/zenodo.25462747](https://doi.org/10.5281/zenodo.25462747) and is linked as supplementary software.

- [Audited English preprint (38 pages)](article/audited-2026-12-28/C65_PREPRINT_AUDITADO_EN.pdf)
- [Audited Brazilian Portuguese article (33 pages)](article/audited-2026-12-28/C65_ARTIGO_AUDITADO_PT_BR.pdf)
- [Zenodo publication and citation](https://doi.org/10.5281/zenodo.25732355)

The editorial revision expands the mathematical exposition and technical overview and moves the Lean certification details to an appendix. Generative AI assisted the investigation, formalization, drafting and internal audit; this work has not undergone independent human academic peer review. The formal certification covers the priced RAM model; transfer to binary multitape Turing machines is a conventional mathematical proof, and full Lean certification of the concrete binary controller remains pending.

**Latest clean Lean verification.** The successful [verify job, run 50680076150](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/runs/50680076150/job/162029741982) on 28 December 2026 checked commit [810aee33](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/commit/810aee33a91ec3d0e3595213fce099228f708d4a): Lean 4.19.0, nine pinned dependencies, the three main targets (C65TimeBound20, C65GainTimeBound21 and C65IdentityTimeBound22), the reported theorem signatures, and exact coverage of 6,567 axiom queries across 598 modules. The three principal theorems report only `propext`, `Classical.choice` and `Quot.sound`; the audit reports no unauthorized axiom. These are reproducibility results, not peer review. No Lean sources or theorem statements changed in this documentation update.

## Earlier scientific reading

The refined edition below is retained as historical material; the scientific page above describes the latest preprint v1.1.

**[List 3-Colouring at Diameter Three via Persistent Weighted Routes (PDF)](article/refined/C65_RESEARCH_ARTICLE.pdf)**, by Wandson Figueira de Ataide, Independent Researcher. The refined article expands the mathematical proofs and reorganizes the exposition of the same three certified results. The [Markdown article](article/refined/C65_RESEARCH_ARTICLE.md), [LaTeX sources](article/refined/), and [article reproduction instructions](article/refined/REPRODUCTION.md) are available here.

| Resource | Link |
| --- | --- |
| Previous technical article | [PDF](article/C65_REVISED_20.pdf) · [Markdown](article/ARTICLE.md) · [LaTeX](article/C65_REVISED_20.tex) |
| Conventional binary simulation appendix | [Markdown](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md) · [PDF](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.pdf) |
| Formal certification in Lean | [Theorem statements](MAIN_THEOREM.md) · [Article–Lean correspondence](CORRESPONDENCE.md) · [Axiom report](AXIOM_REPORT.md) |
| Lean verification instructions | [Reproducibility](REPRODUCIBILITY.md) |
| Existing release and software deposit | [GitHub v1.1.0](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/releases/tag/v1.1.0) · [Zenodo v1.1.0](https://doi.org/10.5281/zenodo.25462747) |

The refined PDF is distributed on GitHub. The existing Zenodo deposit contains the technical edition and the archived software for v1.1.0.

**Result.** For simple graphs of diameter at most three, with colour lists contained in a set of three colours, List 3-Colouring is decidable — and a colouring reconstructible — in deterministic time

> **poly(n) · 2^(O(√(N log₂(N+2))))**

where *n* is the number of vertices and *N* the number of vertices whose list still contains three colours after unit propagation. Lean 4.19.0 with Mathlib verifies the algorithms, their correctness and their running time in the explicit priced RAM model, with no `sorry` and no project-specific axiom. The [binary simulation appendix](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md) gives a conventional mathematical proof of the transfer to deterministic multitape Turing machines. Full binary Lean certification remains pending.

**Context.** For diameter 3 the previously published upper bounds are 2^O((n log n)^(2/3)) (Dębski, Piecyk and Rzążewski, ESA 2021) and 2^(O(n^(2/3−ε))) for ε < 1/33 (Groenland, Koerts and Spirkl, WG 2026). Mertzios and Spirakis (*Algorithmica* 74(1):385–414, 2016) give an NP-hardness reduction of quadratic size; their own ETH statement is for diameter 4, and the diameter-3 consequence that no 2^(o(√n)) algorithm exists is stated in that form by Dębski, Piecyk and Rzążewski (ESA 2021, §1). The bound proved here therefore lies a √log factor above that barrier. See [RELATED_WORK.md](RELATED_WORK.md), and item 8 of the caveats below on the status of ETH.

## The theorem

`SmallDiameterColoring.D3C65.c65_time_bound`, in [`SmallDiameterColoring/C65TimeBound20.lean`](SmallDiameterColoring/C65TimeBound20.lean):

```lean
∃ K : ℝ, 0 < K ∧ ∀ (p : Problem18), Canonical19 p →
  DiameterAtMostThree (simpleOf p.graph) →
  ∃ ticks : Nat, ArticleRAMExecution20 p.graph p.state ticks ∧
    (ticks : ℝ) ≤ K * (p.vertices + 100) ^ 10320 *
      weight 128849018880 (articleMeasure18 p.graph p.state) ∧
    -- soundness, completeness (as an iff), determinism, single-successor
```

with `weight A m = 2 ^ (A * √(m * log₂ (m + 2)))` and `articleMeasure18` counting the ternary lists after closure. `ArticleRAMExecution20` builds a paid input allocation, an actual halting run of a fixed first-order program on the declared tariffed RAM, and a heap representation of the answer: it is an operational execution, not a bound on an assumed one. The degree 10320 and the coefficient 128849018880 are loose accounting constants, not optimisations; see [MAIN_THEOREM.md](MAIN_THEOREM.md) and [MODEL.md](MODEL.md).

### Two further theorems

The package carries two more runtime theorems with the same soundness, completeness-as-an-iff, determinism and operational-execution clauses, and the same weight coefficient:

| Theorem | Module | Problem | Degree |
| --- | --- | --- | --- |
| `D3C65.Gain.c65g_time_bound` | [`C65GainTimeBound21`](SmallDiameterColoring/C65GainTimeBound21.lean) | binary forbidden-pair CSP whose **strong shadow** has diameter at most three | 5220 |
| `D3C65.c65_identity_time_bound22` | [`C65IdentityTimeBound22`](SmallDiameterColoring/C65IdentityTimeBound22.lean) | ordinary list 3-colouring, solved *through* the generalized machinery | 5220 |

The second bounds a different program, `Identity22.solve22`, against the same notion of valid colouring, `Valid G.graph (sem s)`, and has the smaller polynomial degree. This is a second formal derivation of the ordinary bound, not an independent confirmation of it: 463 of the 468 modules behind `c65_time_bound` are also in the dependency closure of `c65_identity_time_bound22`, including the shared definitions, analysis and machine model. All three are built and audited by `scripts/verify.py`, which aborts if any of them is missing from the axiom audit.

## Bit complexity on deterministic multitape Turing machines

The conventional simulation preserves the result and reconstructed colouring of each certified RAM program on its stated promised inputs. With input length `L` and total certified RAM tariff `T`, including initialization, its bit cost is at most `A(T + L + 1)^3` for an absolute constant `A`.

| Obligation and algorithm | Degree in priced RAM | Sufficient binary degree |
| --- | ---: | ---: |
| L14, ordinary C65 | 10320 | 30960 |
| G05, C65-G | 5220 | 15660 |
| G06, ordinary identity specialization | 5220 | 15660 |

The sufficient binary coefficient of √(N log₂(N+2)) is 386547056640 in all three cases. The polynomial can be expressed in the vertex count or the encoded bit length on the promised inputs. The bit-complexity order remains subexponential, and these degrees are proof bounds.

The [historical binary-certification branch](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/tree/binary-certification) preserves the separate experimental FinTM2 implementation. Its [CI run](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/runs/50660020555) built 68 modules, audited the declarations, and reproduced the eight completed executions. These checks concern the staged modules and test results. The universal Lean refinement of the controller remains open.

## Checking that the statement is the right one

A machine-checked proof is only as meaningful as its definitions. These are the ones the statement rests on, and they are short enough to read in full:

```lean
Color      := Fin 3
Coloring n := Fin n → Color
Lists n    := Fin n → Color → Prop
State n    := List (Fin n × Color)        sem s v c := (v, c) ∈ s

Valid G L f := (∀ v, L v (f v)) ∧ (∀ u v, G.Adj u v → f u ≠ f v)
DiameterAtMostThree G := ∀ u v, ∃ p : G.Walk u v, p.length ≤ 3
```

`Valid` is exactly list colouring: every vertex takes a colour from its own list, and adjacent vertices differ. The graph carries proofs of `symm` and `irrefl` and is converted to a Mathlib `SimpleGraph`; the diameter hypothesis uses Mathlib's `Walk`. The input is an explicit list of permitted (vertex, colour) pairs, and `Canonical19 p` requires `p.state.length ≤ 3n` and `p.graph.edges.length ≤ n²`, so padding the encoding is not free.

[CORRESPONDENCE.md](CORRESPONDENCE.md) maps each step of the mathematical argument to the modules that carry it.

## Reproducing the verification

Requirements: Lean 4.19.0 with its Lake, Python 3, Git, and the nine pinned dependencies at the revisions in `lake-manifest.json`. Nothing is downloaded by the verifier itself.

```sh
python3 scripts/verify_integrity.py    # file hashes, before anything is generated
lake exe cache get                     # Mathlib cache for the pinned commit
python3 scripts/verify.py              # build, print statements, audit every theorem
```

`verify.py` checks the toolchain version and the nine dependency commits, re-hashes every source module, rejects proof-hole and kernel-bypass tokens, builds the three main targets, prints their literal Lean statements, and runs `#print axioms` on **6,567 theorems** of the union dependency closure: every theorem whose name is neither private nor compiler-internal. It demands exact name coverage against `verification/EXPECTED_AXIOMS.json` and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. Full command output is written to `verification/generated/`.

For a clean run from a fresh extraction, add `--require-clean`; to point at an isolated toolchain and package snapshot, use `--bin` and `--packages`.

**Executed on a clean Linux runner.** Run [49694093296](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/runs/49694093296) ran the whole of `scripts/verify.py` on `ubuntu-24.04` from a clean clone with no own build cache, and passed: all nine pinned dependency commits matched, the axiom coverage was exact over the 6,567 theorems, and each of the three main theorems reported exactly `propext`, `Classical.choice` and `Quot.sound`. This reproduces the figures below on a machine other than the author's; it is not a third-party review.

Observed axiom distribution over the 6,567 theorems: 2,688 use all three, 1,317 use `propext` and `Quot.sound`, 1,042 use `propext` alone, 6 use `Quot.sound` alone, and 1,514 depend on no axiom at all. None uses anything further. The three main theorems each use all three.

The audit covers every theorem whose name is neither private nor compiler-internal. Excluded names are still checked wherever an audited theorem depends on them, because `#print axioms` is transitive. The list is a strict superset of the 3,194 audited by the earlier baseline: all 3,194 of those names reappear here, with no omissions. The earlier list left out 2,658 theorems that are declared in the same modules, such as structure projections and numbered auxiliary lemmas; the selection rule behind that exclusion could not be reconstructed, so this package applies the rule just stated instead.

## What is **not** claimed

1. **Cost model.** The bound is proved for an explicit *tariffed RAM*: each arithmetic operation is charged by operand bit-size, and the instruction set has no arbitrary-function opcode. The appendix proves deterministic multitape bit complexity by conventional mathematics. Full binary Lean certification and Lean native compiler certification remain outside the verified scope.
2. **Not a pure √n bound.** The exponent keeps the √(N log₂(N+2)) factor.
3. **Constants.** The polynomial degree and the exponent coefficient are sufficient proof constants, never numerically evaluated or tuned. They say nothing about practical running time.
4. **Nothing about P versus NP.** This is a worst-case upper bound for one parameterised problem. (Earlier revisions of this development used the namespace `PNPLean`, for historical reasons; it was renamed to avoid the suggestion.)
5. **No priority or novelty claim.** The comparison above comes from a finite, terminology-sensitive literature search.
6. **Reference implementation.** A Python reference exists (`d3_raiz.py`, SHA-256 `95b53a150296f8840222c2ec44e7bf0dfe88bfef75b15a638437af11a2f55def`) but is **not** proved equivalent to the formalised program. The verified object is the Lean program.
7. **C65-G.** The generalized theorem is asserted only under its stated hypotheses (canonical input, strong shadow of diameter at most three) and has the binary transfer under those same promises.
8. **Status of ETH.** The lower bound cited above is conditional on ETH, which was challenged in October 2026 by claimed 2^o(n) algorithms for 3-SAT; those claims were still unreviewed in December 2026. The Satisfiability Hypothesis of arXiv:2611.02650 would support a comparable bound.

[LIMITATIONS.md](LIMITATIONS.md) states the scope in full.

## Independent Scientific Review

We welcome comments from researchers on the correctness of the arguments, the match between the mathematical statements and the Lean certificates, the relation to prior work, and the complexity analysis. Focused feedback on any of these points is welcome through GitHub Issues. We are also open to scientific collaboration. The manuscript and formal evidence have been audited with AI assistance. The work has yet to undergo human academic peer review.

## Provenance

The Lean sources were developed with AI assistance and verified by the Lean 4 kernel. Kernel acceptance establishes that the proofs are correct relative to the stated definitions; it establishes neither that the definitions are the intended ones — read them above — nor novelty, nor suitability for publication. **This work has not been peer reviewed.** Reports of errors, and of prior art, are welcome as issues.

The namespace was renamed from `PNPLean` to `SmallDiameterColoring` by a mechanical, token-level substitution. After the rename the dependency closure was rebuilt from an empty own build cache and the axiom audit, then covering 3,194 theorems in 468 modules, was repeated; each of those axiom sets was compared with its pre-rename value and found identical. The other 130 modules were added afterwards with the same substitution and were audited only under the new name. The hash manifests were regenerated accordingly.

## Citing

### Article — preprint v1.1

Figueira de Ataide, Wandson (2026). *List 3-Colouring at Diameter Three via Persistent Weighted Routes*. Preprint, version 1.1, 30 December 2026. Zenodo. DOI: [10.5281/zenodo.25797329](https://doi.org/10.5281/zenodo.25797329). Licence: CC BY 4.0. This work has not undergone independent human academic peer review.

Use that version DOI for this edition. The [preprint concept DOI](https://doi.org/10.5281/zenodo.25732354) covers all preprint versions; [v1.0](https://doi.org/10.5281/zenodo.25732355), dated 28 December 2026, remains available as an earlier edition.

### Software — archived v1.1.0

The [Zenodo software deposit v1.1.0 (20 December 2026)](https://doi.org/10.5281/zenodo.25462747) contains the revised article, the binary simulation appendix and the preserved rounds 23–26 extension. For the exact archive, cite the version DOI [10.5281/zenodo.25462747](https://doi.org/10.5281/zenodo.25462747). The [concept DOI 10.5281/zenodo.25268876](https://doi.org/10.5281/zenodo.25268876) follows the version lineage. The [v1.0.1 DOI 10.5281/zenodo.25268877](https://doi.org/10.5281/zenodo.25268877) identifies the earlier deposit. The sources are pinned to the [revised article commit](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/commit/84b33e92a73570e99eac828243a8f8b64f674b9c) and the [binary extension commit](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/commit/17c736ee49f3aac0f32944ed48cfb0057746f919). Use the named ZIP attached to the GitHub release for the exact Zenodo archive. GitHub also generates source archives from the tag. The software remains version 1.1.0, dated 20 December 2026, under Apache-2.0. [CITATION.cff](CITATION.cff) describes that software at the top level and the latest article under `preferred-citation`; the preprint v1.1 is not a new software release.

## Licence

Lean sources and scripts: Apache License 2.0, see [LICENSE](LICENSE), chosen for compatibility with Mathlib. Prose and LaTeX under `article/`: CC BY 4.0, see [article/LICENSE](article/LICENSE). Third-party packages remain under their own licences and are referenced by pinned upstream revisions, not vendored.

## Contents

- [article/C65_REVISED_20.pdf](article/C65_REVISED_20.pdf) — the earlier technical article with the binary simulation appendix.
- [article/C65_REVISED_20.tex](article/C65_REVISED_20.tex) — its LaTeX source (authoritative); [article/ARTICLE.md](article/ARTICLE.md) — Markdown rendering of it, for reading on the web.
- Standalone binary simulation appendix in [Markdown](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md), [LaTeX](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.tex) and [PDF](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.pdf).
- [MAIN_THEOREM.md](MAIN_THEOREM.md) · [MODEL.md](MODEL.md) · [CORRESPONDENCE.md](CORRESPONDENCE.md) · [LIMITATIONS.md](LIMITATIONS.md)
- [AXIOM_REPORT.md](AXIOM_REPORT.md) · [DEPENDENCIES.md](DEPENDENCIES.md) · [REPRODUCIBILITY.md](REPRODUCIBILITY.md) · [RELATED_WORK.md](RELATED_WORK.md) · [NOTICE.md](NOTICE.md)
- `verification/` — expected axioms per theorem, source manifest, baseline evidence.

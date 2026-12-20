# Main theorem and exact scope

`SmallDiameterColoring/D3C65` is a namespace, not a filesystem path. The declaration is `SmallDiameterColoring.D3C65.c65_time_bound` in `SmallDiameterColoring/C65TimeBound20.lean`. Run `lake env lean ReleaseStatements.lean` to print its literal Lean statement.

The three runtime theorems below are checked in Lean in the priced RAM model. All three are built by `scripts/verify.py`.

| Theorem | Module | Problem | Degree |
| --- | --- | --- | --- |
| `D3C65.c65_time_bound` | `C65TimeBound20` | ordinary list 3-colouring, direct proof | 10320 |
| `D3C65.Gain.c65g_time_bound` | `C65GainTimeBound21` | binary CSP whose strong shadow has diameter at most three | 5220 |
| `D3C65.c65_identity_time_bound22` | `C65IdentityTimeBound22` | ordinary list 3-colouring, routed through the generalized machinery | 5220 |

All three carry the same weight coefficient `128849018880` on `weight A m = 2 ^ (A * sqrt (m * log2 (m+2)))`, the same soundness, completeness-as-an-iff and determinism clauses, and an operational RAM execution rather than a bound on an assumed one. This is a second formal derivation of the ordinary bound, not an independent confirmation of it: 463 of the 468 modules behind `c65_time_bound` are also in the dependency closure of `c65_identity_time_bound22`, including the shared definitions, analysis and machine model.

There exists an absolute real K>0 such that every `Solver18.Problem18 p` satisfying `Ordinary19.Canonical19 p` and `DiameterAtMostThree (simpleOf p.graph)` has a natural total charge `ticks` with `OrdinaryControl20.ArticleRAMExecution20 p.graph p.state ticks` and

`ticks ≤ K·(p.vertices+100)^10320·weight(128849018880, articleMeasure18 p.graph p.state)`.

`weight(C,N)=2^(C√(N log₂(N+2)))`. The initial measure is evaluated after closure. The conclusion also states source soundness, equivalence between a successful result and existence of a valid list colouring, uniqueness of the deterministic returned result, and the single-successor property of the actual machine's `dataStep`.

`ArticleRAMExecution20` constructs paid input allocation, `Runs` and `DataRuns` for the fixed program, a halting return configuration and a physical heap root representing the complete source answer. Thus the result includes a concrete operational execution, not merely equality of return values or a bound on an assumed execution provider.

K may be chosen as `(A+1)(B+1)^120`, where A is the fixed computable natural `articleRAMCoefficient20 articleRuntimeCoefficient20` and B>0 is the uniform event-bound constant. B and K have not been numerically evaluated. The polynomial degree and exponent coefficient above are explicit sufficient bounds, not practical optimizations.

## Conventional bit complexity

The [binary simulation appendix](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md) transfers the three published executions to deterministic multitape Turing machines. The argument applies to the same physical input promises, including diameter at most three in the relevant graph or strong shadow. It uses the encoded input length `L` and the certified total RAM charge `T` and proves `B ≤ A(T + L + 1)^3`, including initialization and writing the reconstructed answer. The proof of `v ≤ L+1` uses connectivity and distinct edge records under the diameter promise.

| Obligation | Priced RAM | Conventional binary simulation | Full binary Lean certification |
| --- | --- | --- | --- |
| L14, ordinary C65 | Formally verified in Lean. Degree 10320 | Mathematical proof. Sufficient degree 30960 | Pending |
| G05, C65-G | Formally verified in Lean. Degree 5220 | Mathematical proof. Sufficient degree 15660 | Pending |
| G06, ordinary identity specialization | Formally verified in Lean. Degree 5220 | Mathematical proof. Sufficient degree 15660 | Pending |

All three transfers use the same sufficient coefficient 386547056640 of √(N log₂(N+2)), with `N` measured after the initial propagation of each program. The resulting polynomial degree can be used with the vertex count or the encoded input length. The Lean statements above remain unchanged.

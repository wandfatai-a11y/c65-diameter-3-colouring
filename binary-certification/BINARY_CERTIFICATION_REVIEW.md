# Binary certification review

The [public theorem statements](../MAIN_THEOREM.md) retain their scope in the certified priced RAM model. This review records the questions an external audit should resolve. It attributes no position or conclusion to an external reviewer.

| Audit concern | Evidence in Lean | Scope still open |
|---|---|---|
| Are the three published source executions priced exactly at their RAM tariff? | [Round23ArticleBridge](round23/lean/Round23ArticleBridge.lean) ties the article programs to pointer traces. [Round24CostApplications](round24/lean/Round24CostApplications.lean) contains `ordinary_lowered_with_exact_tariff`, `gain_lowered_with_exact_tariff` and `identity_lowered_with_exact_tariff`. | Use those priced executions as the source of a proved physical controller trace. |
| Are intermediate numbers, memory and addresses accounted for? | [Round23ArithmeticPointer](round23/lean/Round23ArithmeticPointer.lean), [Round23MixedControl](round23/lean/Round23MixedControl.lean), [Round25CostInput](round25/lean/Round25CostInput.lean) and [Round25CostTrace](round25/lean/Round25CostTrace.lean) bound expanded input and reachable state sizes. [Round26HeapInvariant](round26/lean/Round26HeapInvariant.lean) prices the new heap representation by a reachable source prefix. | Prove that the actual controller preserves this relation and charge all scans, copies and transitions under that relation. |
| Does the machine perform actual bit operations from input to output? | [Round24Loader](round24/lean/Round24Loader.lean) and [Round24Emit](round24/lean/Round24Emit.lean) verify earlier physical fragments. [Round25ControlStack](round25/lean/Round25ControlStack.lean) supplies a physical call dispatch. [Round26Controller](round26/lean/Round26Controller.lean) and [Round26Output](round26/lean/Round26Output.lean) define the common complete implementation. | Relate the common postfix parser, instruction catalogue, heap, frame and colour-output loop to the published source. The earlier proved fragments use different interfaces in places. |
| Does the audit cover transitions and distinguish failure from success? | [Round26Inventory](round26/lean/Round26Inventory.lean) gives an exhaustive Lean source classification. [Round26TableAgreement](round26/lean/Round26TableAgreement.lean) proves the relation between execution of the checked table and literal transitions from `initList` to `haltList` when the trace completes with clean auxiliary tapes. | The comparison is between two executions of the ROM. A separate refinement must handle each source case. The branch treating a missing procedure body rejects before the source would finish evaluating its arguments. Reachable catalogue completeness must exclude that discrepancy, or the diagnostic must be aligned. |
| Do executions support the asymptotic claim? | [Results](round26/RESULTADOS_TESTES.md) disclose all 21 cases. [Round24Cost](round24/lean/Round24Cost.lean), [Round25CostTrace](round25/lean/Round25CostTrace.lean) and [Round26MicroBound](round26/lean/Round26MicroBound.lean) give composition and fixed-degree overhead tools, and a checked bound on the depth of each grouped machine instruction. | Exhibit an unconditional end-to-end bound of the form $B\le A(T+L+1)^c$ for these controllers, including input and output, with absolute constants. Timing and fuel observations supply test evidence. |

## Manuscript obligations

- **L14** concerns the ordinary C65 algorithm. `SmallDiameterColoring.D3C65.c65_time_bound` gives the bound in priced RAM. The binary controller trace and its cumulative cost remain open.
- **G05** concerns C65-G. `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` gives the bound for generalized tables in priced RAM. The binary refinement must preserve these tables and the data/output encoding.
- **G06** concerns the identity specialization. `SmallDiameterColoring.D3C65.c65_identity_time_bound22` gives its priced RAM bound. The binary refinement must preserve the embedding and the reconstructed ordinary colouring.

Conventional mathematical simulation would need explicit representations, effective elementary transitions, invariants connecting them to all reached source configurations, and a uniform cost bound. An integral Lean certification would additionally establish the full simulation relation and compose the initial and final tape executions and the cost theorem in Lean.

**Question for independent review**

Are the results already verified, supplemented by a conventional mathematical proof of simulation with fixed-degree polynomial overhead, sufficient to justify the complexity of C65 in a conventional computational model?

**Questão para revisão independente**

Os resultados já verificados, complementados por uma demonstração matemática convencional de simulação com overhead polinomial fixo, são suficientes para justificar a complexidade do C65 em um modelo computacional convencional?

# Article–Lean correspondence

## The twenty lemmas

Each row names the Lean declarations that support the lemma of the same
number in the article. For L14, G05 and G06, the statuses distinguish the
priced-RAM proof in Lean, the conventional mathematical binary transfer and
the pending full binary Lean certification. The [binary simulation appendix](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md) provides the five
simulation lemmas.
The table is generated from `article/C65_REVISED_20.tex` and must not be edited
by hand.

<!-- LEMAS:INICIO (gerado por gerar_correspondencia.py, nao editar a mao) -->

| Lemma | Statement | Lean | Status |
| --- | --- | --- | --- |
| L01 | Closure and the binary terminal | `Exec.saturate_spec` (`Executable`); `Gain.close_spec` (`C65GainClosure17`); `Gain.terminal_complete`, `Gain.terminalSATC_polynomial` (`C65GainTerminal17`); `TwoSAT.solveFullC_polynomial` (`SATFullSolverCost`). | partial — the manuscript describes the binary terminal via the implication graph and its strongly connected components. The certified terminal instead reduces to a binary formula and calls `TwoSAT.solveFullC`, which proceeds by variable elimination and canonicalization. The semantic and polynomial conclusions are proved; the SCC algorithm itself is not formalised in this closure. Solving the same problem within the same polynomial bound is not the same algorithm, and we do not claim it is. |
| L02 | Guarded contraction | `Solver18.equality_trial_complete18`, `.equality_trial_admissible18`, `.equality_trial_measure18` (`C65SolverQuotient18`); `Gain.guardedSolutionEquiv`, `Gain.quotient_shadow_diameter` (`C65GainQuotient17`). | complete |
| L03 | B1: high ternary neighbourhood | `Preliminary18.preliminary_cover18`, `.preliminary_straight_progress18` (`C65PreliminaryContracts18`); `.b1_children_budget18` (`C65PreliminaryBudgets18`); `Gain.Phase18.b1Gain_progress18` (`C65GainPreliminary18`). | complete |
| L04 | B2 and B3: distinct targets through short lists | `Collective.collective_branch_contract` (`C65Collective17`); `Persistence.phase_branch_coverage` (`C65Persistence17`); `Preliminary18.b2_children_budget18`, `.b3_children_budget18` (`C65AsymmetricDispatch18`); `Gain.strong_binary_path2_pin`, `.strong_binary_path3_pin` (`C65GainPaths17`). | complete |
| L05 | B4: common-neighbour union | `Preliminary18.Eligible18` (`C65Preliminary18`); `.preliminary_cover18`, `.preliminary_straight_progress18` (`C65PreliminaryContracts18`); `.b4_nonadjacent_children_budget18` (`C65AsymmetricDispatch18`). | complete |
| L06 | Abundance of all-ternary routes | `C65.Geometry17.local_selected_abundance` (`C65LocalGeometry17`); `.selected_endpoint_injective`, `.selected_orientation` (`C65Geometry17`); `Parameters18.quantitative18` (`C65Quantitative18`). | complete |
| L07 | Polynomial seed family and first moment | `bijective_single_count17`, `bijective_pair_count17`, `bijective_sample_size17` (`C65Affine17`); `marked_inverse_mass_bounds17` (`C65Weighted17`); `Parameters18.primeValue18_spec` (`C65Quantitative18`); `C65.Parameters17.simultaneous_parameters`. In the sources the rate is `sampleRate18 m = cutoff18 m / primeValue18 m`, and the hypothesis $p\Delta\le1/2$ appears as $\mathrm{rate}\cdot\Delta\le1/4$. | complete |
| L08 | Endpoint loads and the second moment | `C65.Geometry17.source_marker_coefficient`, `.destination_eligible_mass_bound` (`C65EndpointLoads17`); `affine_weighted_second_moment17` (`C65Weighted17`); `endpoint_energy_mean17` (`C65SampleEnergy17`). | complete |
| L09 | Deterministic trimming | `trim_loss_square17`, `bestSeed_average17` (`C65Trimming17`); `trim_seed_from_moments17` (`C65SeedSelection17`); `concrete_good_sample17` (`C65GoodSample17`); `IntegerWeights18.pure_integer_seed_eq18` (`C65IntegerWeights18`). The constant is concrete: `chooseGoodSeed17` instantiates the cutoff as $64\,m\,(j/P)$, so $K=64$. | complete |
| L10 | Marking creates a binary first interior | `Persistence.marked_live_route`, `.target_migration`, `.target_never_moves_back` (`C65Persistence17`). | complete |
| L11 | Surviving mass and distinct targets | `Survival.surviving_mass` (`C65Survival17`); `Persistence.migrated_target_load_le_two` (`C65TargetLoads17`); `Macro.surviving_phase_progress` (`C65PhaseInvariant17`); `Controller18.Certified18.exit_spec` (`C65PhaseCoverage18`), whose conclusion is literally $\mu(\text{initial})<8192\cdot\mathrm{lost}$, that is $\eta=1/8192$. | complete |
| L12 | Counting all phase alternatives | `Controller18.actual_tree_trace_bound18` (`C65TreeCounting18`); `Analysis18.trace_envelope_subexponential18` (`C65PhaseEnvelope18`); `Controller18.forest_coverage18` (`C65PhaseCoverage18`). | complete |
| L13 | Recurrence closure | `Analysis.psi_finite_drop` (`C65Potential17`); `Analysis18.macro_envelope_conservation18` (`C65PhaseEnvelope18`); `Solver18.article_vertex_event_bound18` (`C65GlobalBound18`); `Analysis20.full_run_absorption20` (`C65FullEnvelopeOverhead20`); `c65_time_bound` (`C65TimeBound20`). The choice $A(1-\sqrt{1-\eta})>B$ is the theorem `Analysis18.phase_contraction_slack18`, literally $`phaseExponent18`+1\le`globalExponent18`\cdot(1-\sqrt{1-1/8192})$. | complete |
| L14 | Bit complexity and reconstruction | `IntegerWeights18.route_exact18`, `.mass_binary18` (`C65IntegerWeights18`); `InputBounds20.graph_input_bits_canonical20` (`C65InputBounds20`); `OrdinaryControl20.article_initialized_RAM_bound20` (`C65OrdinaryRAMCosts20`); `c65_time_bound` (`C65TimeBound20`). | Priced RAM: formally verified in Lean. Binary simulation: conventional mathematical proof. Full binary Lean certification: pending. See [the binary appendix](article/ARTICLE.md#sec:binary-appendix). The SCC implementation and the operational equivalence of the historical Python reference remain outside the Lean certificate. |
| G01 | Strong shadow and propagation | `Gain.completePermutations_exact`, `.closed_no_singleton_ternary`, `.normalizeLoops_models` (`C65Gain17`); `Gain.close_spec` (`C65GainClosure17`); `Gain.reduceGain_equisat` (`C65GainTerminal17`). | partial — no certified breadth-first diameter check was identified in this closure; the diameter is a hypothesis of the main theorem rather than something the program verifies. The reference to SCC inherited from L01 is also uncertified. |
| G02 | Transport along a simple path | `Gain.local_path_transport` (`C65Gain17`); `Gain.transportedList_mem`, `.transportedList_card`, `.strong_binary_path2_pin`, `.strong_binary_path3_pin` (`C65GainPaths17`). | partial — local edge transport and the complete proofs for the lengths two and three actually used by B2/B3 are formalised, but no generic gauge statement for a simple path of arbitrary length $t$, with the full recursive construction of the $f_i$, was identified. |
| G03 | Quotient under a functional correspondence | `Gain.guardedSolutionEquiv`, `.internal_constraint_kept`, `.parallel_constraint_kept`, `.quotient_strong_image`, `.quotient_shadow_diameter`, `.quotient_two_ternaries_drop` (`C65GainQuotient17`). | complete |
| G04 | Corrected B4 with gains | `Gain.Phase18.Eligible18` (`C65GainSelection18`); `Gain.correspondence_branch_cover` (`C65GainBranch17`); `Gain.twoChild_gain_b4_progress` (`C65GainClosure17`); `Gain.Phase18.b4_gain_budget18` (`C65GainB4Budget18`). The two conventions coexist in the sources: `Preliminary18.Eligible18` selects $\Delta$ or $E$ by adjacency, while `Gain.Phase18.Eligible18` uses $E$ per class for every pair. The generalized rule does not replace the ordinary one, which has its own proof of the sharper threshold. | complete |
| G05 | Transport of the complete weighted argument | `Gain.gain_quiet_b4_count`, `.gain_selected_abundance` (`C65GainBridge17`); `Gain.Phase18.gain_macro_concrete_subexponential18` (`C65GainConcrete18`); `Gain.Phase18.b4_gain_budget18` (`C65GainB4Budget18`). `Gain.c65g_time_bound` (`C65GainTimeBound21`). | Priced RAM: formally verified in Lean. Binary simulation: conventional mathematical proof. Full binary Lean certification: pending. See [the binary appendix](article/ARTICLE.md#sec:binary-appendix). |
| G06 | Ordinary colouring as a specialization | `Gain.identity_strong`, `.ordinary_models`, `.ordinary_shadow` (`C65Gain17`); `Gain.encodedState_measure` (`C65GainBridge17`). `c65_identity_time_bound22` (`C65IdentityTimeBound22`); `transformed_measure22` (`C65IdentitySemantics22`); `Identity22.solve22`, `Identity22.program22`, `Identity22.RAMExecution22`. | Priced RAM: formally verified in Lean. Binary simulation: conventional mathematical proof. Full binary Lean certification: pending. See [the binary appendix](article/ARTICLE.md#sec:binary-appendix). |

<!-- LEMAS:FIM -->

## Correspondence for the binary appendix

The [appendix source map](article/binary-appendix/MAPA_CORRESPONDENCIA_LEAN_APENDICE.md) identifies the Lean premises for the conventional proof. Its five lemmas establish input initialization, the representation of reachable configurations, simulation of RAM steps, physical output and the global cubic overhead. This transfers all three priced-RAM bounds to a conventional multitape bit model under the original promises. The universal theorem for the concrete binary Lean machine remains open.

## Scientific assertions

| Scientific assertion | Source modules / declarations |
| --- | --- |
| Exact singleton closure and rejection | `Executable`, `saturate_spec`; physical `C65OrdinaryPropagation19` and `C65OrdinaryControlArticle20.article_propagation_execution20` |
| Polynomial binary-list terminal | Preserved verified SAT/elimination modules; `C65OrdinaryLeafOutput20` |
| Preliminary branching and exact quotient lifting | `C65SolverContracts18`, `C65SolverQuotient18`, `C65OrdinarySelector20`, `C65GainOrdinaryTrial20` |
| Quiet-state path geometry | `C65Quiet18.phase_ready18` and path modules17–20 |
| Deterministic weighted affine sampling and trimming | Sampling/moment modules17–18; `C65Sampling*20` |
| Frozen routes and target migration | `C65SampleController18.forest_certified18`; `C65SamplingGrow20` and `C65SamplingForest20` |
| Complete mathematical event envelope | `C65ConcreteBudget18.ordinary_macro_budget18`, `C65GlobalBound18.article_vertex_event_bound18` |
| Closed executable recursion and reconstruction | `C65OrdinaryControlCatalog20.solve_fuel_closed_execution20`, `C65OrdinaryControlArticle20.article_control_closed_execution20` |
| Uniform total price including discarded candidates | `C65OrdinaryControlRuntimeCosts20.solve_price_global_bound20`, `C65OrdinaryControlArticleCosts20.article_price_full_events20` |
| Paid input and heap simulation | `C65InputBounds20`, `InputBuild15`, `HeapControl14.eval_pointer_execution`, `C65OrdinaryRAMCosts20.article_initialized_RAM_bound20` |
| One-time global overhead absorption | `C65FullEnvelopeOverhead20.full_run_absorption20` |
| Final deterministic operational theorem, ordinary | `SmallDiameterColoring.D3C65.c65_time_bound` (`C65TimeBound20`) |
| Strong shadow of a binary forbidden-pair instance | `Gain.strongShadow`, `Gain.completePermutations_exact` (`C65Gain17`) |
| Generalized runtime theorem, C65-G | `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` (`C65GainTimeBound21`) |
| Identity transfer: ordinary solved through C65-G | `SmallDiameterColoring.D3C65.c65_identity_time_bound22`, `Identity22.solve22`, `Identity22.RAMExecution22` (`C65IdentityTimeBound22`); `transformed_measure22` (`C65IdentitySemantics22`) |

The English article states the fixed constants and full final composition. The standalone statement query prints the literal central types; the source manifest gives every transitive own-module hash. Source-level event bounds and operational execution theorems are deliberately listed separately.

The three runtime theorems share the weight coefficient `128849018880` and differ in the program and input class they concern and in the polynomial degree: 10320 for the direct ordinary proof, 5220 for C65-G and for the identity transfer. This is a second formal derivation of the ordinary bound, not an independent confirmation of it: 463 of the 468 modules behind `c65_time_bound` are also in the dependency closure of `c65_identity_time_bound22`, including the shared definitions, analysis and machine model.

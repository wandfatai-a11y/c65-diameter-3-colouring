# Axiom report

The source dependency closure is the union of the closures of the three runtime theorems and contains **6,567** theorem declarations with public names. Their exact names and individual expected axiom lists are in `verification/EXPECTED_AXIOMS.json`. `ReleaseAxioms.lean` queries every one with real `#print axioms` commands; the audit covers every theorem whose name is neither private nor compiler-internal. Excluded names are still checked wherever an audited theorem depends on them, because `#print axioms` is transitive.

All three main theorems — `SmallDiameterColoring.D3C65.c65_time_bound`, `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` and `SmallDiameterColoring.D3C65.c65_identity_time_bound22` — depend only on `propext`, `Classical.choice` and `Quot.sound`, and the verifier aborts if any of the three is absent from the audit.

Observed distribution: 2,688 use all three axioms, 1,514 use none, 1,317 use `propext` and `Quot.sound`, 1,042 use `propext` alone, and 6 use `Quot.sound` alone.

This audit is a strict superset of the 3,194-theorem audit of the earlier baseline: every one of those names reappears here, with no omissions. That earlier list excluded 2,658 theorems declared in the same modules, such as structure projections and numbered auxiliary lemmas; the selection rule behind the exclusion could not be reconstructed, so the rule stated above is applied instead.

These values come from the actual successful Windows baseline audit of identical source bytes; they are not generated from an axiom assumption. The supplied verifier repeats the commands, requires exact name-set coverage, compares the individual reports and rejects every axiom outside the three allowed foundational constants. It also rejects source tokens associated with proof holes or kernel bypasses.

This audit has now been executed on Linux: run [49694093296](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/runs/49694093296) on `ubuntu-24.04`, from a clean clone with no own build cache, completed successfully on 16 December 2026, reporting `axiom_coverage_exact: true` over all 6,567 theorems and exactly the three allowed axioms for each of the three main theorems. Dedicated release-query status is tracked in `verification/BASELINE_EVIDENCE.json`; generated full outputs from a reproduction belong in `verification/generated/`. Neither finite tests nor an integrity manifest substitutes for kernel checking.

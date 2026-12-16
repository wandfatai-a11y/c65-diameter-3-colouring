# Axiom report

The verified source dependency closure contains 3,194 public theorem declarations. Their exact names and individual expected axiom lists are in `verification/EXPECTED_AXIOMS.json`. `ReleaseAxioms.lean` queries every one with real `#print axioms` commands. `SmallDiameterColoring.D3C65.c65_time_bound` depends only on `propext`, `Classical.choice` and `Quot.sound`.

These values come from the actual successful Windows baseline audit of identical source bytes; they are not generated from an axiom assumption. The supplied verifier repeats the commands, requires exact name-set coverage, compares the individual reports and rejects every axiom outside the three allowed foundational constants. It also rejects source tokens associated with proof holes or kernel bypasses.

The package contains no claimed fresh Linux run. Dedicated release-query status is tracked in `verification/BASELINE_EVIDENCE.json`; generated full outputs from a reproduction belong in `verification/generated/`. Neither finite tests nor an integrity manifest substitutes for kernel checking.

# Computational model

The common machine is a fixed first-order program with explicit calls, environments, natural values, lists and pairs. `CommonMemory14` and `HeapControl14` refine its `Eval` relation to explicit allocated cells, references, frames and finite machine traces. Arbitrary Lean functions are not opcodes.

Scalar arithmetic, comparisons and equality have explicit size-sensitive tariffs; allocation, access, copying, scans and reconstruction are paid. `InputBuild15` constructs the initial environment `[edgesVal G,stateVal s,nat n]`. The header is a binary natural. This value is distinct from the recursive tuple `[nat n,edgesVal G,stateVal s]` and earlier wire encodings.

Put S=n+e+L+1 for physical list-entry counts e and L. S is structural size, not literal bit length. The encoded weight is bounded separately by `10(S+10)^2`. Input initialization and memory/address/word bounds are discharged before absorbing the operational overhead. Large counters and factorial weights are not artificially assumed to fit O(log n) bits.

The complete event envelope E includes rejected candidates and unvisited siblings; it is not passed to the machine to generate its answer. The proved operational price is at most `C0(S+100)^170(E+1)^4`; paid memory execution is bounded by `A0(S+100)^5100(E+1)^120`. Canonical input lengths imply `S+100≤(n+100)^2`. The event theorem and a single global absorption give degree `2·5100+120=10320` and exponent coefficient `120·1073741824=128849018880`.

The simulation overhead is a fixed polynomial on the total run. It is not multiplied afresh at each recursion level. This is certification within the declared tariffed RAM semantics, not native compiler certification or a completed binary-machine simulation.

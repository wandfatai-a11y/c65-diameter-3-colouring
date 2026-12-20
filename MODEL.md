# Computational model

The common machine is a fixed first-order program with explicit calls, environments, natural values, lists and pairs. `CommonMemory14` and `HeapControl14` refine its `Eval` relation to explicit allocated cells, references, frames and finite machine traces. Arbitrary Lean functions are not opcodes.

Scalar arithmetic, comparisons and equality have explicit size-sensitive tariffs; allocation, access, copying, scans and reconstruction are paid. `InputBuild15` constructs the initial environment `[edgesVal G,stateVal s,nat n]`. The header is a binary natural. This value is distinct from the recursive tuple `[nat n,edgesVal G,stateVal s]` and earlier wire encodings.

Put S=n+e+L+1 for physical list-entry counts e and L. S is structural size, not literal bit length. The encoded weight is bounded separately by `10(S+10)^2`. Input initialization and memory/address/word bounds are discharged before absorbing the operational overhead. Large counters and factorial weights are not artificially assumed to fit O(log n) bits.

The complete event envelope E includes rejected candidates and unvisited siblings; it is not passed to the machine to generate its answer. The proved operational price is at most `C0(S+100)^170(E+1)^4`; paid memory execution is bounded by `A0(S+100)^5100(E+1)^120`. Canonical input lengths imply `S+100≤(n+100)^2`. The event theorem and a single global absorption give degree `2·5100+120=10320` and exponent coefficient `120·1073741824=128849018880`.

The Lean results above concern the declared tariffed RAM semantics. The [binary simulation appendix](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md) gives a separate conventional mathematical proof for deterministic multitape Turing machines. Its five lemmas implement input initialization, a shared heap of binary references, the RAM successor operations, and physical extraction and serialization of the already reconstructed answer. The encoded bit length in this argument is `L_bin`, distinct from the structural count `L` in the preceding analysis.

The global bit bound is `B ≤ A(T + L_bin + 1)^3`. The cubic factor applies once to the total RAM execution. The sufficient degrees are 30960 for ordinary C65 and 15660 for both C65-G and the ordinary identity specialization, with a common sufficient coefficient 386547056640 of √(N log₂(N+2)). The diameter promises provide the length comparison for expressing the bound in either the vertex count or encoded input length.

Full binary Lean certification remains pending. The experimental controller of rounds 23 to 26 and its tests are recorded on the [historical binary-certification branch](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/tree/binary-certification). The appendix's conventional proof does not use the correctness or time of that controller as a premise.

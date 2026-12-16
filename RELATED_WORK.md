# Related work and scope of originality claims

The preparation made twelve new directed queries on 13 December 2026, supplementing the previous internal search. No equivalent or superior **general** bound was identified in this finite search. This is not a certificate of novelty, priority or exhaustive coverage.

## Known general comparators

Groenland, Koerts and Spirkl explicitly give List3Coloring on diameter-three n-vertex graphs a bound `2^O(n^(2/3-epsilon))` for fixed epsilon<1/33 (Theorem1). Their preliminary reductions, branching and structural analysis are relevant known antecedents. [WG2026 primary article](https://drops.dagstuhl.de/storage/00lipics/lipics-vol376-wg2026/html/LIPIcs.WG.2026.19/LIPIcs.WG.2026.19.html).

Dębski, Piecyk and Rzążewski give the earlier general diameter-three bound `2^O((n log n)^(2/3))`. Their square-root-log statement concerns diameter **two**, as Theorem7 distinguishes; it is not an existing diameter-three theorem. [ESA2021 primary article](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2021.37).

For clarity about the certified exponents, N≤n gives `sqrt(N log₂(N+2))≤sqrt(n log₂(n+2))`. For every fixed alpha>1/2, the ratio `sqrt(log₂(n+2))/n^(alpha-1/2)` tends to zero. Thus the proved C65 exponent is asymptotically smaller than those two **stated upper-bound exponents** (for the WG range, alpha=2/3-epsilon>1/2). This elementary comparison is a textual asymptotic argument, not a separately claimed Lean comparison theorem or a claim that measured practical running times improve. The very large fixed polynomial degree is retained.

## Known methods, adaptations and candidate contributions

Universal hashing and finite-family averaging have longstanding antecedents. Low-degree polynomial families over finite fields provide k-wise independence. These general tools are known; kernel checking does not make their use new. C65's particular affine-permutation family and exact load estimates must still be checked in their own hypotheses. [Carter–Wegman1979](https://www.sciencedirect.com/science/article/pii/0022000079900448), [Wegman–Carter finite-field construction](https://www.fi.muni.cz/~xbouda1/teaching/2009/IV111/Wegman_Carter_1979_Universal_hashing.pdf).

The candidate distinctive combination is: a fixed route per endpoint pair, orientation by initial interior degree, inverse-degree weights, one deterministic affine margin, pruning both weighted endpoint loads, and preservation of useful routes through target migration. The generalized strong-shadow adaptation additionally keeps complete permutation matchings, arbitrary extra forbidden pairs and exact guarded quotients. No priority claim is made for this combination or its adaptation. No new general algorithm with the same combination was located by the recorded queries, which remains a limited negative search result.

General correspondence colouring is relevant terminology, but a planar diameter-two DP4-colourability theorem is not a general three-value CSP upper bound. Similarly, a strong-shadow diameter assumption cannot be replaced by a graph containing arbitrary empty/partial constraints: those do not force useful propagation. [Restricted DP-colouring result](https://arxiv.org/abs/1910.10312).

ETH lower bounds require their exact class and parameter hypotheses; they neither prove pure square-root optimality nor contradict a square-root-log bound. No P-versus-NP or optimality conclusion is asserted. [Mertzios–Spirakis primary manuscript](https://durham-repository.worktribe.com/OutputFile/1677836).

The generalized C65-G operational theorem is included in this package under its own hypotheses; no comparison with the literature on that generalized problem is made. Published comparators, verified C65, textual exponent comparison and candidate originality questions are separate statements.

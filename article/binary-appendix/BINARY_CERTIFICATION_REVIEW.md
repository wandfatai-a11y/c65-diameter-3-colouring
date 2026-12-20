# Binary certification review

## Current publication status

For L14 (ordinary C65), G05 (C65-G) and G06 (ordinary via identity), the status is the same at each proof layer.

| Layer | Status |
|---|---|
| Priced RAM | Formally verified in Lean under the hypotheses of the three published theorems. |
| Binary simulation | Conventional mathematical proof in the [revised appendix](C65_BINARY_SIMULATION_APPENDIX_EN.pdf). |
| Full binary Lean certification | Pending. |

The proof constructs a deterministic binary multitape simulation of the certified RAM traces with $B\le A(T+L+1)^3$. It covers physical input parsing, the size of reachable configurations, each kind of source transition, and writing the reconstructed colouring. It transfers the sufficient RAM degrees 10,320, 5,220 and 5,220 to binary degrees 30,960, 15,660 and 15,660. In each case the sufficient coefficient of $\sqrt{N\log_2(N+2)}$ is 386,547,056,640. $N$ is measured after initial propagation. The proof concerns promised inputs and worst-case upper bounds.

The external technical audit found the five lemmata and the transfer satisfactory, with one wording correction in Lemma 1. The revised proof treats zero and one vertex separately and uses walks between every pair of vertices to establish connectivity when $v\ge2$. A spanning tree then gives $v-1$ distinct edges with physical witnesses. For the strong shadow, each witness comes from a physical forbidden-pair record and the record's keys determine its endpoints.

## Historical binary extension

The existing [binary-certification branch](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/tree/17c736ee49f3aac0f32944ed48cfb0057746f919/binary-certification) is preserved, including its [historical review](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/blob/17c736ee49f3aac0f32944ed48cfb0057746f919/binary-certification/BINARY_CERTIFICATION_REVIEW.md) and [successful historical workflow](https://github.com/wandfatai-a11y/c65-diameter-3-colouring/actions/runs/50660020555). The workflow reproduces the extension and eight completed tests. Of the 21 archived test instances, 13 remained inconclusive within their time or fuel budgets. The concrete Round 26 FinTM2 still requires an end-to-end source refinement and cost proof in Lean. The conventional proof simulates the original priced RAM directly and makes no claim that this FinTM2 is its proved implementation.

See the [Lean correspondence map](MAPA_CORRESPONDENCIA_LEAN_APENDICE.md) for the fixed declarations and the [integrated article](../ARTICLE.md#sec:binary-appendix) for the complete proof. The existing Zenodo DOIs identify the earlier deposited material. This appendix is part of the revised GitHub publication.

# Limitations and publication status

- The theorem uses the explicit canonical representation: state length≤3n and edge-list length≤n², finite vertex indices, three colours and ambient diameter≤3. Oversized encodings require their additional length to be paid separately.
- The RAM programs, initialized traces, output representation and tariffed cost are verified in Lean. The [binary simulation appendix](article/binary-appendix/C65_BINARY_SIMULATION_APPENDIX_EN.md) proves the bit complexity of the three algorithms by conventional mathematics on the promised inputs. Full binary Lean certification and Lean native compiler correctness remain outside this certificate.
- The exponent retains √(N log₂(N+2)); it is not a pure √N bound. The large absolute polynomial degree is a sufficient proof bound, not a performance claim.
- The generalized forbidden-pair problem C65-G is now inside this package: `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` is built and audited here, under the hypothesis that the *strong shadow* has diameter at most three. Its weight coefficient equals that of the ordinary theorem; only the polynomial degree differs (5220 against 10320). The generalized binary transfer uses the same promise about the strong shadow. Its full binary Lean certification also remains pending.
- A successful Linux run of the full verifier is recorded in `verification/PUBLICATION_SCOPE.json`, together with the commit it covers. Later commits need their own run. The current PDF is generated from the LaTeX article and included appendix.
- Related-work searches are finite and terminology-sensitive. Kernel acceptance establishes neither scientific novelty nor priority, publication suitability, or a conclusion about P versus NP.
- This work has not been peer reviewed.

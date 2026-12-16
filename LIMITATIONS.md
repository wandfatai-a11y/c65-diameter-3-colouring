# Limitations and publication status

- The theorem uses the explicit canonical representation: state length≤3n and edge-list length≤n², finite vertex indices, three colours and ambient diameter≤3. Oversized encodings require their additional length to be paid separately.
- The RAM program, initialized traces, output representation and tariffed cost are verified. No complete binary/Turing controller or Lean native compiler correctness claim is made.
- The exponent retains √(N log₂(N+2)); it is not a pure √N bound. The large absolute polynomial degree is a sufficient proof bound, not a performance claim.
- The generalized forbidden-pair problem C65-G is now inside this package: `SmallDiameterColoring.D3C65.Gain.c65g_time_bound` is built and audited here, under the hypothesis that the *strong shadow* has diameter at most three. Its weight coefficient equals that of the ordinary theorem; only the polynomial degree differs (5220 against 10320). What remains open is the same as for the ordinary theorem: the cost model is the declared tariffed RAM, with no binary or Turing-machine certification.
- Linux CI is supplied as configuration. No successful Linux run is claimed unless independent generated records establish it. LaTeX source is provided; no compiled PDF is claimed.
- Related-work searches are finite and terminology-sensitive. Kernel acceptance establishes neither scientific novelty nor priority, publication suitability, or a conclusion about P versus NP.
- No public repository has been created or updated. Authorship, licensing and publication require the owner's separate choices.

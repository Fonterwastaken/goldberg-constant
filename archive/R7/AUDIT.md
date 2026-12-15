# R7 review and publication gate — 2026-12-15

Status: same-assistant re-audit plus fresh arithmetic implementation; **not an independent human review** and not a Lean kernel verification.

## What was checked
- Re-read the original Bergweiler–Eremenko arXiv:1111.2296, Theorems 1.1–1.5, §5 proof of Theorem 1.3 and Corollary 5.2. The trace and radial-slit bounds used in the draft match the published formulas.
- Checked the core area formula by Gauss–Bonnet (Euler characteristic 1-q), cyclic lift injectivity, length-area comparison, funnel contribution including other lifts, weighted rearrangement on the negative half-cylinder, and cusp integral. No error identified in this re-audit; independent scrutiny is still required.
- Cross-checked the cusp collar statement with McMullen's course notes, §2.9, and Fanoni's thesis, Theorem 2.9.
- Ran the archived R6 verifier, which ran R1–R5 arithmetic checks. Wrote a new standalone verifier using a different arctangent identity and alternative Taylor enclosures for cosh and exp. It ran successfully.
- The new main lower bound does not use a rounded value of mu, the monodromy arguments, collision estimates or extremal compactness. The q=2 case is proved separately by the core estimate. The claimed residual reduction does use the published numerical inequality mu<0.026; it is separated from the unconditional proposed lower bound.
- Numerical upper bounds and finite arithmetic are certified by Python rational assertions, not by Lean. The local environment does not have Lean/lake. R6 contains explicit analytic assumptions rather than proofs of them.

## Publication scope
Main candidate: A2 >= 489/50000, from the finite-core area and cusp-tail estimate. The exact conjecture A2=mu remains open in this project. G1 and G8 remain unresolved. Do not label the full conjecture solved or the analysis Lean-verified. Do not claim first priority based on a limited literature search. R2 and R5 ancillary claims are intentionally outside the manuscript's main theorem.

## Questions for a reviewer
1. Is the cyclic cover description, including the isometric lift of the outer funnel and the negative half-cylinder core restriction, valid in the stated class?
2. Is the injectivity-based weighted area bound valid for arbitrary embedded annuli in the outer homotopy class, including portions projecting into other lifts of the funnel?
3. Are the standard area-2 cusp neighborhoods disjoint from the boundary geodesic in this setting, and is the tail estimate sufficient?
4. Does the use of Dubinin's estimate in this normalization and the trace estimate of BE apply without any additional hypotheses?
5. Is a finite-core area bound of this form already in the literature? Are there stronger published bounds for A2?

## Release gate
- [x] Review note PDF and TeX prepared.
- [x] Fresh exact rational verification executed.
- [ ] External mathematical review and corrections.
- [ ] Lean compilation and analytical formalization (optional for a traditional analytic preprint, required for a Lean-verified claim).
- [ ] Author attribution and AI-use disclosure finalized by the author.
- [ ] Public repository / preprint submission. No accessible Goldberg GitHub repository found; no public upload performed.

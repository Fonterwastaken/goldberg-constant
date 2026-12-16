# G12–G13: formalization ledger and review gates

## Scope and reproducibility

This branch concerns the historical 2015 derivative problem and the radius-constrained extremal function M(r). It does not settle A₂.

Verified baseline: the unconditional counted-multiplicity unboundedness and no-maximizer theorems in Goldberg/Problem1b.lean passed Lean 4.19.0 / Mathlib and the eight-theorem dependency audit at revision 9c5c3da79d20bf890432f0e5a64b917e8540e75a39815b810ef06635bdf913c7, Actions run 49735626495.

New paper results: PROBLEM_1B_SHARP.md, Theorems A and B. These are complete proposed analytic proofs subject to specialist review. No priority claim.

New formal sources:
- Goldberg/Problem1bSharp.lean: odd Basel sum, hyperbolic-sine majorant, diameter coordinate identity, exact scalar endpoint reductions, Poisson kernel equality case, Schwarz deficit identity and scalar rigidity.
- Goldberg/Problem1bRadius.lean: actual CountedAdmissible radius-constrained class, actual sSup, monotonicity and quadratic witness, epsilon formulation of the sharp limit conditional on UpperInput and LowerInput.

The workflow checks every listed theorem for unexpected kernel axiom dependencies. **A passing conditional theorem is not a proof of its hypotheses.** The new full-build run was queued when this ledger was written; the older baseline is the only independently observed successful build at that point. See https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49738658206 for exact-revision status. Earlier expanded run 49737753941 failed in the scalar module; the error was investigated and a fix committed.

## Exact remaining analytic obligations

1. Degeneration and compactness: build a normal-family theorem for functions omitting 0 and 1 away from moving exceptional points; exclude isolated poles of a finite spherical limit; extend convergence over the exceptional points via the maximum principle; use Rouché with multiplicity on circles to establish the degeneration and attainment lemma.
2. Classical modular cover: define the elliptic modular lambda in the q-disk, prove its range, zero-free and simple-zero conditions and subordination/lifting in the one-puncture class. Nehari (1947), pp. 79–81 supplies the corresponding published mathematical theorem but not a Lean theorem.
3. Modular product and cusp: derive the odd logarithmic series from the theta products; formalize the complex series comparison and the uniform expansion at the cusp q=-1. The scalar majorant module alone does not establish this connection to lambda.
4. UpperInput: combine (1)–(3), Schwarz on the diameter disk and Harnack on fixed subdisks. Translate the sequential limsup estimate into the quantified uniform estimate in Radius.lean.
5. LowerInput: prove analytic principal perturbation properties and local root counting, uniform growth on the closed half-plane, both Rouché counts, and the explicit v parameter realization. Translate the family of witnesses into the quantified lower estimate in Radius.lean.
6. Rigidity: inner scale via local division and rescaling; bulk via Schwarz–Pick equality case; boundary scale via cyclic subordination, Schwarz–Pick and the first odd Fourier term phase gap. Formalize compact-open convergence on expanding domains, not evaluation outside the disk.

## Review checklist

- Count all 1-points, not merely two selected distinct points.
- The upper proof applies to all admissible sequences; no symmetry or finite-r maximizer assumption is used.
- The perturbation in the lower proof supplies uniform growth even in tangential approaches to the modular cusp; the right half-disk and central disk counts exhaust the entire domain.
- The lower family is constructed for every r sufficiently close to 1, not only a selected sequence.
- Normalize by rotating the outer 1-point, and remove the imaginary constant of the logarithm; the phase-gap step fixes the remaining rotation in the boundary layer.
- Theorems A/B are not the classical theorem for B itself. Nehari's 1947 subordination and sharp radial growth are explicitly credited.
- The historical source has inconsistent rendered and parsed dates/content; current open status and originality are unconfirmed.
- No independent reviewer was contacted or external submission made. Self-audit and literature search are not independent review.
- Do not use the project as an announcement of a solved open problem before these distinctions are resolved.

## Publication acceptance criteria

An unconditional Lean certificate of Theorem A must prove the epsilon formulation for the actual RadiusClass and M without UpperInput or LowerInput as hypotheses. For Theorem B it must define the actual admissible sequences and prove their profile convergence. Neither condition is met by the new scalar/reduction files. The analytic manuscript can be reviewed independently of formalization. Exact finite-r extremizer uniqueness and a second-order expansion are outside the proved claims.

## Subsequent G12 revision — simpler analytic architecture (2026-12-16)

The paper proof has been revised in PROBLEM_1B_SHARP.md and PROBLEM_1B.md:
- Degeneration and the lower witness root count use Banach contraction / local derivative injectivity rather than Rouché. Rouché remains only for the optional fixed-radius attainment assertion.
- The perturbation is T(w)=w+β+ε log(1+w), not the earlier square-root perturbation. It has a unique real preimage of 1, and its real part grows uniformly at infinity in the closed half-plane.
- Bulk rigidity uses Schwarz–Pick equality rather than Herglotz/Fatou.
- Cyclic subordination can be proved by the local inverse at the simple q-cusp, a universal lift on H, and identity-theorem propagation of nome periodicity. This avoids formal computation of the punctured disk fundamental group.
- The upper bound and phase gap use modular reduction and the six mod-2 cosets rather than Jacobi products. The improved phase estimate is π²/m² at a pole cusp p/m (p,m odd and coprime) and at most zero elsewhere. In particular every phase other than −1 has limsup at most π²/9. Radial approaches attain the pole-cusp values. The proof uses the classical SL₂(Z) transformations and the uniform q-expansion, not a new identity for theta products.

Formal sources and observed CI:
- Run 49738658206, exact commit f74c0bf031965f75fa3a25ecd878d2e5339383befdeed848bca4b25a337dd1fc: all eight original reports and all seven scalar reports passed; the radius module stopped at a redundant tactic. The offending tactic was removed.
- The new radial_majorant_limit in Problem1bSharp.lean uses Tannery's theorem and HasDerivAt of sinh at zero. Runs 49740223468 and 49740675489 exposed respectively an unconstrained numerator and the remaining equality 8*h=h*8. Both were fixed. Current source commit 5ba3fc90d79c917c23c5b8ea815348b4c47f5fc578043b261af4f61683af5b2a is being checked by run 49741198448 (last observed queued). Do not count this as green.
- Goldberg/Problem1bAnalytic.lean implements contraction root count with an actual complex derivative and unique simple 1-point, plus three half-plane perturbation lemmas.
- research/upstream/Problem1bModular.lean defines the actual q-function B=1−modularLambdaH_cusp from NoWanderingDomains at revision 0a6497b0cc9ed39a6a705bf013449635894b56d0. Its targets include holomorphy, exact 1-point, omission of zero, derivative at 0, exact cusp inversion and two-sided lambda cusp norm bounds. The source also audits Montel, the universal covering, Schwarz–Pick, the log lemma and the leading q-expansion. The upstream library uses Lean/Mathlib v4.33.0, unlike the root v4.19.0, so the two builds are isolated. Dedicated run 49741347583 was queued at the last check; neither new bridge is yet verified.
- A symbolic regression check enumerated all six determinant-one matrices mod 2 and verified their inverse rational transformations exactly; 100-digit numerical theta evaluations at three pole cusps corroborated the asymptotic coefficient. These checks are supplementary, not proof.

The remaining kernel obligations are substantially smaller but not closed: unify the toolchain for the final theorem; use upstream normality to handle moving exceptional points; implement periodic descent from the universal lift; complete the modular-reduction bound and uniform cusp expansion; assemble the full uniform UpperInput and LowerInput for RadiusClass; formalize the complex convergence of the profiles. The optional fixed-radius attainment and the independent review/priority gate are separate. No claim of unconditional Lean proof of Theorems A/B is made.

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
5. LowerInput: prove analytic principal square-root perturbation injectivity, uniform growth on the closed half-plane, both Rouché counts, and the explicit v parameter realization. Translate the family of witnesses into the quantified lower estimate in Radius.lean.
6. Rigidity: inner scale via local division and rescaling; bulk via Herglotz/Fatou equality case; boundary scale via cyclic subordination, Schwarz–Pick and the first odd Fourier term phase gap. Formalize compact-open convergence on expanding domains, not evaluation outside the disk.

## Review checklist

- Count all 1-points, not merely two selected distinct points.
- The upper proof applies to all admissible sequences; no symmetry or finite-r maximizer assumption is used.
- The square-root perturbation in the lower proof supplies uniform growth even in tangential approaches to the modular cusp; the right half-disk and central disk counts exhaust the entire domain.
- The lower family is constructed for every r sufficiently close to 1, not only a selected sequence.
- Normalize by rotating the outer 1-point, and remove the imaginary constant of the logarithm; the phase-gap step fixes the remaining rotation in the boundary layer.
- Theorems A/B are not the classical theorem for B itself. Nehari's 1947 subordination and sharp radial growth are explicitly credited.
- The historical source has inconsistent rendered and parsed dates/content; current open status and originality are unconfirmed.
- No independent reviewer was contacted or external submission made. Self-audit and literature search are not independent review.
- Do not use the project as an announcement of a solved open problem before these distinctions are resolved.

## Publication acceptance criteria

An unconditional Lean certificate of Theorem A must prove the epsilon formulation for the actual RadiusClass and M without UpperInput or LowerInput as hypotheses. For Theorem B it must define the actual admissible sequences and prove their profile convergence. Neither condition is met by the new scalar/reduction files. The analytic manuscript can be reviewed independently of formalization. Exact finite-r extremizer uniqueness and a second-order expansion are outside the proved claims.

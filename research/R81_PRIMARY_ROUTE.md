# R81 — consolidated proof route and release obligations

This is a dependency map, not a proof of Goldberg's conjecture. The proposed
classical proof combines existing exact certificates with the R79 continuous
Fourier envelope and R80 second-order straightening. The strict release
criterion remains the unconditional Lean theorem Goldberg.goldberg_final.

## Primary route: round annulus, no slit estimate

Use the exact cutoff mu < 0.0255 (its analytic realization remains a formal
obligation), and assume A2 < mu. Choose an actual extremal admissible
configuration; classical attainment is Goldberg's theorem as recalled in
Bergweiler–Eremenko (2013), introduction. Attainment is essential before
using stationarity; an arbitrary counterexample need not be stationary.

The round-annulus argument of research/round/PROOF.md reduces the absolute
trace to <18, using the exact cutoff. The Gamma(2) congruence restricts the
hyperbolic trace to 6, 10, 14. The reduced-word bound of BE Theorem 3.1,
together with actual monodromy and mass identification, reduces the word
length to at most 7. The existing cyclic enumeration leaves five profiles:
(2,1), (3,1), (3,2), (4,1), (4,3). Two-point configurations are handled
by the definition of mu. This is a proposed route for formal assembly:
actual hyperbolicity, trace bound and peripheral winding must be linked
to an actual configuration, not assumed as inputs.

For (3,1), (4,1), (4,3), the existing cert_extra.py and check_extra.py
provide exact arithmetic conditional Jensen bounds. Main CI 49886523979
reported upper bounds 2.003732956285523, -2.4186072117996353 and
4.26024506050391 respectively, versus lower bounds 3.49, 4.653333333333333,
4.653333333333333. These displayed decimals are reports of exact rational
comparisons, not new exact rational endpoints. The actual modular series
identification and Poisson inequality applications remain formal obligations.
R77 supplies a simpler alternative for (3,1) with upper bound <3.1.

For (3,2), R74 verifies all four conditional Jensen boxes, maximum
3488144083914/10^12 <3.49. For (2,1), R74 verifies the four derivative
boxes, maximum 790715932/10^9 <0.8. The stationary obstruction in this
last case applies only to the extremal and after actual variation.

The round-only route removes Dubinin's slit estimate and finite-core area
lemma from the primary dependency path, at the price of formally connecting
the existing trace-14 coefficient certificates. R66's slit route is an
alternative, not a second mandatory proof path.

## Actual Fourier recovery

R79_ACTUAL_ENVELOPE.md derives continuous-line bounds for both residual axes.
check_r79_envelope.py checks the scalar comparisons with exact rational
Taylor remainders. ActualHalfGrid.lean and ResidualFourier.lean are candidate
Lean links from actual sampled log to recovered coefficients. Their current
interfaces still require the continuous envelope in Lean. Then derive actual
source composition and derivative/Jensen upper bounds, including the trace-14
profiles if using the round-only route. Python replay is not kernel acceptance.

## Actual variation

R80_SECOND_ORDER_STRAIGHTENING.md replaces differentiated normalized MRMT
with a genuine smooth disk flow and O(t^2) correction. The corresponding
R80SecondOrder.lean and UniformPrincipalCorrection.lean source files target
the cancellation and uniform principal-solution displacement. Prove the
disk flow, its conformality off the compact transition, smooth Beltrami
reflection, normalization/uniqueness, and actual transport. R71's audited
transport/no-descent statements can then be applied. No existence of the
required family is asserted by the conditional statements alone.

## Release gate

1. Unconditional actual monodromy classification and exact cutoff.
2. Actual minimizer (including exclusion of degenerate limits and preservation
   of admissible multiplicities).
3. Actual Fourier identification and exclusions in the same Lean environment.
4. Actual realized variation and contradiction at the minimizer.
5. Theorem Goldberg.goldberg_final, clean transitive axiom audit and full CI.
6. Independent mathematical review and literature/priority check before
   announcing a verified solution.

Do not count pending compilation or source-level derivations as closed gates.
No external review has occurred.

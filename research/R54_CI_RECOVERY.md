# R54 — CI recovery, before R55

Acceptance: the exact current revision must pass library compilation and the full active dependency audit. The release gate must separately pass only when the unconditional theorem exists. This is not a relaxation of the target.

Observed runs:
- 49754869279: upstream success. Verified Configuration deck, Poisson identity, finite factorization, and other listed foundations.
- 49756999001: main failure. The three array and five winding statements, plus three weighted soundness statements, report standard dependencies. New failures are casts in R47Accumulation (72,89) and primitive/integral rewrite in R46InfinityExclusion (45,105).
- 49756756834: upstream failure. Both theta pairings report standard dependencies; the quotient equality fails at 4*(pi*i*tau/4)=pi*i*tau.

Patch: use Mathlib's exact existing circleIntegral.integral_eq_zero_of_hasDerivWithinAt (v4.19.0, Mathlib/MeasureTheory/Integral/CircleIntegral.lean) for the primitive-circle result instead of re-proving the integration theorem. Explicitly type continuity hypotheses for the two lambda integrands. Normalize Nat casts in the accumulation, with analogous proactive base fix in R48. Normalize the theta exponent using ring. Check every module imported by Goldberg.lean rather than maintaining an incomplete manual list. Upstream triggers include the copied theta modules. All actual fixes require CI confirmation. No changes to Model.lean, the conjecture, or the release gate.

R55 cannot count as completed until actual sample enclosures, periodic Laurent recovery and analytic majorization are checked. D01–D08 and all eight core gates remain open. No external review or claim of proof.

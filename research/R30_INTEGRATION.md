# R30 — first integrated configuration / modular covering bridge

Observed run 49735583043 (8f5e9184): exact arithmetic, all active Lean library modules and theorem dependency audit passed. Only the unconditional release gate failed. The repository does not yet prove A₂=μ.

The pinned NoWanderingDomains source defines modularLambda on the disk via the Cayley map and modularLambdaH on the upper half-plane. Its theorem modularLambdaH_eq_iff_gamma2_orbit identifies the fibres with Gamma(2)-orbits; modularLambdaH_gamma2_invariant proves invariance. The theorem goldberg_round_annulus_lift had already compiled in the isolated upstream job.

R30 integrates the actual, unchanged Goldberg/Model.lean with that library under the upstream Lean v4.33.0 toolchain. ConfigurationLift.lean derives the omission property directly from the finite marked sets and applies the audited lift. It then derives a pointwise Gamma(2) deck relation for w -> w+2*pi*i using exponential periodicity and the fibre theorem. The new source is pending CI; it does not yet prove a single fixed matrix for the whole strip. That is the next geometric step, using uniqueness of covering lifts on the connected strip, then winding numbers and the trace/word estimate.

This is intentionally an incremental integration of the model, not an unverified migration of all previously compiled v4.19 modules. The main release gate remains unchanged. The integrated upstream job compiles Model.lean and the new bridge in the same Lean environment and audits their theorem dependencies. A green result there does not establish an unconditional final theorem.

Remaining substantive dependencies: fixed deck action and its winding/word identification; modular product or a certified theta-series alternative; infinite Fourier/Jensen certificate soundness, exact cutoff in the actual model, and a formal realization of admissible minimizer variations. The published BE conjecture is not marked solved by this change. No independent review has been obtained.

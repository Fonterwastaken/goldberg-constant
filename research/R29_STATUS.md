# R29 — CI repairs and certified real scalar bounds

Observed run 49733546497: all exact arithmetic checks passed, including trace-14; R27CertificateSoundness compiled and all three printed dependencies were standard. R23Weights failed on the dependent Pi.single application and R24Factorization on an elementary field identity. R29A replaces the ambiguous expression by the already typed basis and completes the identity with ring. New build must be observed.

Observed upstream run 49731494507: all 3856 selected build jobs passed, eight foundation theorems and both convex and round-annulus lifting bridges printed standard axioms. The periodic mean/strip width bridge failed on two derivative function coercions and one linear inequality. R29B repairs those specific errors; no success is claimed before the next build.

R29Trace14.lean uses Mathlib's Real.exp_bound' on [0,1] and exact rational Taylor computations, followed by exp_nat_mul and monotonicity of log, to derive the R28 scalar contradiction. The new source is pending CI. This avoids treating the three numerical inequalities as additional hypotheses. The geometric slit and cyclic cover comparison remain separate.

The original paper, arXiv:1111.2296, pp. 19–20, Corollaries 5.1–5.2, already gives the five and three extremal word classifications; R28 is an exact rational version of the latter reduction using our exact radius cutoff, not a new exclusion first discovered here. The original paper's printed numerical approximations in Corollary 5.2 contain apparent decimal typos; the exact comparison in R28 avoids relying on them.

The unconditional theorem is still absent. The upstream toolchain remains separate from the main project; a successful separate audit does not make upstream theorems importable in the v4.19 build. Remaining critical dependencies: integrated toolchain/analytic lift and monodromy, exact two-point cutoff in the model, complete coefficient generation and series bounds, admissible minimizer variation and final theorem. No independent review or scientific priority is established.

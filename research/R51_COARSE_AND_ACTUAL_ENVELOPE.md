# R51 — coarse scalar Jensen certificate and actual theta envelope integration

Status: partial progress only. The new Lean files have not been compiled. No complete gate closed.

## D04 / D05, G03

The R50 small certificate was reproduced locally on a manually copied version of the repository's exact rational interval primitives and checker. The output was exactly 2622131/1000000, with 22 actual function samples and 17 Fourier modes. This confirms arithmetic reproducibility, not analytic soundness of the entire proof.

The computed boxes allow much simpler outward bounds. The constant term is <= -17/10. The magnitudes of A_1,...,A_8 at scale 1000 are bounded by [726,178,15,3,1,1,1,1]; those of A_-1,...,A_-8 by [2313,310,31,5,1,1,1,1]. Since exp(.26)<1.3, the Taylor terms in the W bound may be replaced by (13/10)^j-1. Let R=.159688, r=.0255, E=.05063, U=.26, sigma=1.376, b=.38. The resulting exact rational W and P bounds are <2.8 and <.34 respectively. Inserting these coarse bounds, with pi<22/7, yields the exact upper

  -1.7 + 6*(22/7)*E + 2.8 + .34 + R*(3U+2.8) + 3r/(1-r)
  = 259636690967/85268750000 < 31/10 < 349/100.

The new R51Coarse31 Lean module contains the actual finite rational bounds and scalar implication. check_r51_coarse31.py replays the rounded input bounds directly from R50. This is intentionally a weaker upper estimate but far easier to audit. The original sharper result is preserved. The real analytic coefficient-box proof and the proof that the Poisson extension meets this upper bound are still missing.

## D04, actual modular lambda

ActualThetaEnvelope.lean attempts to combine the R49 geometric theta estimates with the actual upstream modularLambdaH definition. The fundamental domain gives y^2>=3/4, hence y>173/200; pi>3.14 gives pi*y>2.7161. The first nine nonnegative exponential terms at 2.7161 sum to >14, so |q|<1/14. Match the paired series to the R49 normalized series, apply the complementary quotient and the six modular orbit norm boxes, and derive the height bound from the determinant and integer lower row of the Möbius matrix. In this way the desired global inequality for actual lambda is stated without added analytic hypotheses.

The new workflow copies the actual R35 theta-tail and R49 envelope sources to the v4.33 upstream environment and compiles them in dependency order. This integrates the relevant two environments without pretending the entire main project has already migrated. The imported source may need porting; all new theorem statements remain pending kernel verification. The global bound alone does not establish D04: periodic logarithm, real Fourier symmetry, Laurent representation and concrete sample enclosures still need full formalization.

## D01/D02/D03/D06/D07/D08

No new complete proofs in these groups. D01 still needs a two-point witness, D02 deck/winding correspondence, D03 geometric trace and length proof, D06 preservation of multiplicities in a normal limit, D07 application of the actual uniform derivative bound, D08 actual admissible Beltrami variations. The prior classical candidate arguments and exact release criteria are unchanged. The original theorem is not a verified breakthrough.

## CI

R50 main queued and upstream in progress when checked; R47–R49 no complete pass. Local container has no Lean executable and cannot reach GitHub directly; GitHub connector commits the sources, Actions must verify them. Do not count uncompiled source as a theorem. Core 0/8, shared 0/8, integrated proof 0/1, publication 0/2.

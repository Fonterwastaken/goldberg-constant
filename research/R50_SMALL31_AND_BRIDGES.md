# R50 — small (3,1) certificate and actual modular/Montel bridges

Status: partial progress, not a proof of the conjecture. The shorter exact interval checker was executed locally using a copy of the original cert_extra interval primitives. It passed with upper ceiling 2622131/1000000. The Lean sources await CI. No full gate is closed.

## D04/D05: a much smaller certificate for profile (3,1)

R21's coarse Jensen argument needs no moment cancellation for (3,1). Keep its constants r=51/2000, R=.159688, E=.05063, U=.26, sigma=1.376, b=.38, M=640, q0=.208. R49 gives the target logarithm envelope on |y|<=1/4 using the global modular bound. The two-line samples at ±1/20 have Fourier envelope M*.29^|n| for n!=0. At an odd integer axis center 3, subtracting a constant imaginary part from the periodic logarithm makes the coefficients real; its real part is even in x because T(-conj w)=6-conj T(w) and lambda(6-conj tau)=conj(lambda(tau)).

Use N=20 grid points (instead of 128) and retain K=8 positive and negative modes (instead of 16). For each height, evenness pairs x=i/N with 1-i/N. Thus evaluate only i=0,...,10, weight endpoints once and the interior twice. The exact cosine quadrature error is <=2 M*.29^(N-K)/(1-.29^N) for all |n|<=K, from the sum of omitted congruence classes. The linear term from Re H-log|lambda| affects only the two means, where it cancels in the average. Two-height recovery is unchanged.

At every grid point |q|<.3 is checked by outward integer intervals. Retain only theta terms with j<=3. The omitted complex tails have norms <=.3^20/(1-.3^10) for S2 and 2*.3^16/(1-.3^9) for S3, from the quadratic exponent gap. Inflate real and imaginary component intervals by the tail bounds. Evaluate log|lambda| as log16-pi Im tau+2 log|S2|^2-2 log|S3|^2. The actual theta identities and all interval operations still require kernel certification.

For coefficients A_j enclosed by the resulting 17 intervals, define W=sum_(0<|j|<=8) |A_j| sigma^|j| (exp(|j|U)-1)+2M b^9/(1-b). Define Pos=sum_(1<=j<=8) |A_j| sigma^j R^j+M b^9/(1-b). The full Wiener-tail and positive Poisson extension bounds follow exactly as in R21, replacing the cutoff 16 by 8. The checker verifies

P(beta) <= upper(A0)+6 pi E+W+Pos+R(3U+W)+3r/(1-r) <= 2.622131 < 2.7 < 3.49.

The lower bound 3.49 follows from normalized Poisson-Jensen at a 1-point, as in R35 and R21, for all configurations of this profile. The exact arithmetic check uses no mpmath or floating-point decisions. It was run locally with a copy of the existing interval primitive implementation; CI now runs the same short checker directly against the repository copy. This is a smaller proof certificate, not a stronger numerical bound than the original 2.003733 upper estimate. It is not a Lean theorem and does not close G03. The original stronger checker remains intact.

## D04: use the actual pinned upstream modular identities

The upstream library already proves jacobi_identity, theta nonvanishing, S/T transformation laws and the SL2Z generator theorem, as well as fundamental-domain reduction. R50 adds the complementary quotient, the q sign shift, the paired complementary theta identity, invariance of the six cross-ratio values under S and T, and the actual modular orbit reduction to the standard fundamental domain. This is implemented in research/upstream/ModularOrbit.lean. These are source-level bridges to real modularLambdaH, not declarations of the conclusions as new premises. They await the upstream toolchain's CI. The remaining work is to instantiate R49's actual norm envelope using the paired q-series on that same toolchain, establish the Fourier analytic real-part formula and periodic Laurent representation, and certify the concrete 22 sample intervals. A single toolchain is still required.

## D06: actual family normality

The pinned upstream Montel-Caratheodory theorem for ordinary holomorphic functions omitting 0 and 1 already gives normality into the Riemann sphere. The new ConfigurationMontel.lean applies it directly to the family of original Configurations whose marked points are inside r, on the annulus r<|z|<1. The omission and differentiability hypotheses follow from the model's exact fibre specifications. This constructs the normal-family step without requiring it as an external premise. It does not yet exclude infinity or poles, prove uniform convergence on disks, preserve exact local orders, or construct the minimizing Configuration. The R47 classical argument explains these remaining steps. Source awaits CI.

## D01/D02/D03/D07/D08 and release

The remaining analytic obligations are unchanged. Latest R49/R48/R47 main CI runs are queued at start; the completed R46B run 49755101070 failed, though arithmetic tests and the theta/DFT/critical-point statements printed standard axioms. The earlier array and contour errors already have pending R47 fixes. No new compiled result is claimed, and no queued run counts as a pass. Core 0/8, shared dependencies 0/8, integrated proof 0/1, publication 0/2. All original acceptance tests remain unchanged.

References: Bergweiler–Eremenko, Goldberg's constants, arXiv:1111.2296 (published 2013); pinned NoWanderingDomains revision 0a6497b0cc9ed39a6a705bf013449635894b56d0, Apache-2.0, JacobiIdentity, GammaTwoInvariance, and MontelCaratheodory. R50's new bridge uses existing theorems with attribution and asserts no scientific priority.

# R31 — replace the modular product with short theta series

This is a new certificate generator using the exact definition of modularLambdaH in the pinned NoWanderingDomains library. It does not claim that the full generator is formalized in Lean. The CI test compares independently derived analytic expressions using the same interval arithmetic primitives.

Let q=exp(pi i tau). Pair the integer terms n and -n in theta3, and n and -n-1 in the normalized theta2. Then
theta3=1+2 sum_(n>=1) q^(n²)=S3,
theta2=2 exp(pi i tau/4) (1+sum_(n>=1) q^(n(n+1)))=2 exp(pi i tau/4) S2.
Hence lambda=16q (S2/S3)^4, and log|lambda|=log16-pi Im tau+2 log|S2|²-2 log|S3|². For |q|<=Q<1, truncating both sums after J gives errors
e3=2 Q^((J+1)^2)/(1-Q^(2J+3)),
e2=Q^((J+1)(J+2))/(1-Q^(2J+4)).
These follow by comparing successive exponent gaps with the first omitted gap. For J=12 and Q<=.65 the total error is <10^-30. Inflate real and imaginary interval endpoints by these errors. The resulting complex interval need not be contained in the error disk, only contain it.

## Global Fourier envelope without the modular product

For tau in the upper half-plane choose a standard SL(2,Z) fundamental-domain representative tau'. Its imaginary part is >=sqrt(3)/2 and <=max(Im tau,1/Im tau), since Im(gamma tau)=Im tau/|c tau+d|². Thus |q'|<1/14. For theta3 and theta4 (the latter given by alternating signs), summing geometric majorants yields 11/13<=|theta_j|<=15/13. For S2 the corresponding bounds are 194/195<=|S2|<=196/195. The resulting exact scalar comparisons give
8|q'|<|lambda(tau')|<32|q'|,
1/4<|1-lambda(tau')|<4,
using the standard theta identity 1-lambda=(theta4/theta3)^4.
The two transformations lambda(tau+1)=lambda(tau)/(lambda(tau)-1) and lambda(-1/tau)=1-lambda(tau) generate the six fractional-linear expressions in lambda' and 1-lambda'. Thus for any such representative,
|log|lambda(tau)|| <= pi Im tau' + log128.
The original Fourier envelope constants (700 for G1, 300 otherwise) still hold on the certified horizontal sub-strips, including the term 2m pi Im w from the logarithm correction. No product formula is used in this new argument.

The required standard fundamental-domain reduction, theta transformations, Jacobi identity, and summability are present or have close counterparts in the pinned library; exact matching of theorem statements and a formal end-to-end implementation remain obligations. R31 supplies a simpler analytic target rather than asserting that these dependencies have all been composed.

## Reproduction

After the existing G1, G8 and round certificate generation, run python3 research/check_theta_coefficients.py /tmp/g8-jensen/modular_coefficients.json. It checks all 33 modes for five profiles, comparing enclosures computed by theta series with the original modular-product enclosures. The offset DFT alias bound is justified as in R27. Overlap is a consistency check, not by itself a proof of either method. The certificate uses rigorous interval enclosures for each expression under the stated classical analytic identities. The newly added CI run has not yet been observed to pass.

Remaining: port these exact interval operations and the theta-series generator to a single verified Lean environment, connect to the actual modular map, finish the infinite-series majorization and the variation. The unconditional release gate remains unchanged.

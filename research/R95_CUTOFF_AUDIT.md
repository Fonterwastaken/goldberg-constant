# R95 — independent audit of the strict two-point cutoff

Status: exact algebra and classical comparison verified in this iteration; the new Lean source has not yet been accepted. This cutoff is an auxiliary result using a published conformal representation, not a proof of the conjecture.

## Source and direct geometry

Bergweiler–Eremenko, Goldberg's constants, arXiv:1111.2296v1, §§7–8, equations (7.3), (7.5), (8.3), (8.4), gives a conformal quadrilateral Q3: the unit disk minus the two disks tangent internally at ±1 with radius s−1, s=sqrt(2). The centers are ±(2−s). They give a=J(cos(πω)), q=−a+sqrt(a²−1), μ=(−1+sqrt(1−q²))/q, where ω is the harmonic measure of one removed circle at 0, and J(t)=(t+1/t)/2. Their Theorem 1.5 identifies this μ with the minimum in the two-point class.

For z≠−1 set u=(1−z)/(s(1+z)); for z≠1 put v=u(−z). Direct algebra gives

Re u=(1−|z|²)/(s|1+z|²),
s|1+z|²−(1−|z|²)=(s+1)(|z+2−s|²−(s−1)²),
2uv=1.

Consequently on Q3, 0<Re u,Re v<1. The left inner boundary, except −1, has Re u=1, and the outer boundary, except both tangencies, has Re u=Re v=0. The right inner boundary follows by symmetry. These identities were checked independently in the polynomial ring with s²=2 using SymPy exact symbolic reduction; the candidate Lean statements are in Goldberg/R95MuGeometry.lean.

## Boundedness and comparison at the exceptional tangencies

Take the actual W of MU_CUTOFF.md. It is the real part of a holomorphic function on Q3. On 0≤Re u≤1 and b≥7/4, each term of Re F_b(u) is a/(a²+y²), with a≥3/4. It lies in [0,4/3], so |Re F_b(u)|≤4/3. Likewise for v. Thus W is uniformly bounded, including approaches to either tangency, although Im u and Im v need not be bounded.

The independently recomputed numerator of 1−W on Re u=1 has degree 11 and a denominator with positive coefficients. All 12 Bernstein coefficients on [0,1] and all 12 shifted power coefficients on [1,∞) were strictly positive in a separate SymPy exact polynomial computation. Therefore W≤1 on each inner boundary. On the outer boundary W=0, directly from Re u=Re v=0.

Let H be the sum of the two harmonic measures on Q3, so 0≤H≤1. At all non-tangency boundary points its limits are the indicated constant Dirichlet values: this follows from conformal boundary correspondence on the smooth circular arcs of the published quadrilateral (equivalently, local regularity by a tangent exterior disk). Define Dε=W−H+ε log(|z−1||z+1|/4). It is harmonic in Q3. At every ordinary boundary point limsup Dε≤0, since |z±1|≤2 in the closed disk. At the two tangencies Dε→−∞, since W and H are bounded. For any positive δ, compactness of the boundary supplies a collar on which Dε≤δ. If Dε exceeded δ anywhere, its positive maximum would occur in the interior, since outside the collar we have a compact subset of Q3. The harmonic maximum principle on its connected component would force it constant, contradicting the boundary limits. Thus Dε≤δ; let δ↓0, then ε↓0 to obtain W≤H.

This explicitly deals with all exceptional boundary approaches. It neither assumes continuity of W at the cusps nor uses an unverified numerical solution of the Dirichlet problem. The comparison remains a classical argument, not yet formalized in Lean. An alternative formal route is to pull back W and H to the conformal disk, obtain holomorphic real-part representatives using Mathlib's harmonic conjugate theorem on a ball, and use the maximum modulus principle with the same logarithmic barrier. Actual conformal witness existence and the published boundary correspondence must still be formalized.

## Direct scalar estimate (without half-angle tangent identity)

Symmetry gives H(0)=2ω. Let h=H(0). For t=cos(πω)∈(0,1), a=(t+t^{-1})/2 and sqrt(a²−1)=(t^{-1}−t)/2, so q=−t. Rationalizing BE (7.5) gives

μ=t/(1+sqrt(1−t²)), t=cos(πh/2).

The exact center bound, computed independently from the rational W coefficients and the lower rational sqrt(2), is W(0)>0.96758009>0.96757. Thus h>0.96757. Put d=π(1−h)/2. We have 0≤d<B=35673/700000, using π<22/7. Then t=sin d, sqrt(1−t²)=cos d>0. Using sin d≤d and cos d≥1−d²/2,

μ ≤ d/(2−d²/2) < B/(2−B²/2) < 51/2000.

The last comparison was independently checked with exact Fraction arithmetic. The rational upper bound B/(2−B²/2) is about 0.025497269. The new scalar Lean candidate r95_BE_scalar_cutoff uses this direct representation rather than assuming a tangent formula. It still takes the BE conformal representation as a premise.

## Release status

No new complete formal gate is closed. R95 adds actual domain geometry, boundedness and scalar comparison source, with the classical comparison independently checked in detail. It does not construct the conformal witness in Lean, prove the remaining modular classification, establish all G1/G8 hypotheses, or supply an independent referee report. All earlier final publication gates remain mandatory.

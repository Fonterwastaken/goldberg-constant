# Exact nome-series bridge via the discriminant, avoiding the Jacobi triple product

This is an alternative analytic proof of the classical identity required by the original release target. It is not a new novelty claim. The proof below uses established modular transformations and q-product formula for the discriminant, already available in Mathlib and the pinned upstream library. The complete bridge is not yet a Lean certificate.

Let τ∈H, q=exp(πiτ), and let Δ be the normalized modular discriminant. Put

    A(τ)=Δ(τ/2), B₀(τ)=−Δ((τ+1)/2), C(τ)=2¹² Δ(2τ).
    a(τ)=θ₂⁴ θ₃⁴ θ₄¹⁶/16,
    b(τ)=θ₂⁴ θ₄⁴ θ₃¹⁶/16,
    c(τ)=θ₂¹⁶ θ₃⁴ θ₄⁴/16.

All theta functions in the second row are evaluated at τ. Each of the six functions is holomorphic and zero-free on H. This follows from the proven theta nonvanishing theorems and discriminant nonvanishing.

## Exact transformation of the three ratios

Write R=(A/a,B₀/b,C/c). Under T: τ→τ+1, the three numerator functions transform as (−B₀,−A,C). This follows from Δ(τ+1)=Δ(τ). The three denominators transform in exactly the same way, since θ₂ gains exp(πi/4) and θ₃ and θ₄ exchange. Thus T exchanges R₁,R₂ and fixes R₃.

Under S: τ→−1/τ, the numerator functions transform as τ¹²(C,B₀,A). The first and third follow immediately from Δ(−1/z)=z¹²Δ(z), at z=2τ and z=τ/2. For the middle, put u=(τ+1)/2. The matrix

    γ = [[1,−1],[2,−1]] ∈ SL(2,Z)

sends u to (u−1)/(2u−1)=(τ−1)/(2τ), with denominator 2u−1=τ. The weight-12 slash identity for Δ therefore gives Δ((τ−1)/(2τ))=τ¹²Δ(u). This gives the claimed middle transformation.

For the denominators, the S formulas exchange θ₂,θ₄, fix θ₃, and multiply each by (−iτ)^(1/2). Each monomial has total degree 24, so the common factor is (−iτ)^12=τ^12. Thus S exchanges R₁,R₃ and fixes R₂.

Consequently V(τ)=max_i |R_i(τ)−1| is invariant under all of SL(2,Z), since S,T generate it.

## Uniform cusp normalization

The standard leading estimates, uniform in Re τ as Im τ→∞, are

    θ₂(τ)^4/(16q)→1,  θ₃(τ)→1,  θ₄(τ)→1.

The discriminant q-product gives A/q→1, B₀/q→1, C/(2¹²q⁴)→1. For the second, the nome at (τ+1)/2 is −q, explaining the sign in B₀. These limits are uniform in Re τ; the product tends to 1 as its nome tends to 0. The denominator monomials have identical leading terms: a/q→1, b/q→1, c/(2¹²q⁴)→1. Therefore all R_i→1 uniformly as Im τ→∞.

## Maximum principle

Assume V(τ₀)>0 at some τ₀. Reduce τ₀ to the standard fundamental domain F by a modular matrix; V is unchanged. Choose a height Y above the reduced point such that V<V(τ₀)/2 for Im τ>Y. The truncated fundamental domain F∩{Im τ≤Y} is compact. The continuous V attains a maximum m≥V(τ₀)>0 there. Since V is invariant and every point has a representative in F, this is a global maximum on H. One index i realizes m at a point of H. The holomorphic function R_i−1 therefore has a maximum of its modulus on the connected open half-plane, so it is constant by the maximum-modulus theorem. Its cusp limit is zero, contradicting m>0. Hence V≡0.

We obtain the three identities A=a, B₀=b, C=c without invoking the Jacobi triple product or assuming a new modular-form theorem.

## The exact cube identity

Since λ=θ₂⁴/θ₃⁴ and the established Jacobi identity is θ₂⁴+θ₄⁴=θ₃⁴,

    1−λ = θ₄⁴/θ₃⁴.
    −Δ(τ/2)/Δ((τ+1)/2) = A/B₀ = a/b = (1−λ)^3.

The discriminant q-product also gives

    A/B₀ = ∏_{n≥1} [(1−q^n)/(1−(−q)^n)]^24
          = [∏_{j≥0}(1−q^(2j+1))/(1+q^(2j+1))]^24.

Absolute convergence permits cancellation of even terms. The original B_series is the eighth power of this odd product by the complex Taylor expansion of log and the absolute double-series rearrangement; see Problem1bSeriesRearrange and Problem1bSeriesProduct. Hence B_series(q)^3=B_concrete(q)^3 for q≠0 in the unit disk, and also at zero (both equal 1).

Both functions are continuous and zero-free on the disk: for B_series use local uniform absolute convergence of the exponent, and for B_concrete use the proved nome holomorphy/nonvanishing. Their ratio is a continuous map from the connected disk to the three cube roots of unity, so constant. It equals 1 at q=0. Thus the original exact series is identical to the actual modular function throughout the disk.

## Formal implementation obligations

The above replaces the unlocated triple-product theorem by a finite list of standard dependencies already present in Mathlib/upstream: the discriminant slash identity and q-product, theta S/T transformations and leading estimates, compactness of the truncated fundamental domain, and the maximum-modulus theorem. The remaining Lean work is to instantiate the three ratios, certify their transformations and uniform cusp limits, apply the compact maximum principle, cancel the even product factors and establish continuity of the series. No exact equality is assumed in the final release.

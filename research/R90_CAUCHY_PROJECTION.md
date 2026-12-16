# R90 — direct Cauchy projection for the G1 analytic error

Status: classical analytic argument plus exact rational arithmetic; new Lean source not yet accepted. This replaces the R88 Bessel projection for the seven-mode approximation only. It does not assert that the actual modular composition, uniform approximation or extremal variation has been kernel checked.

Let r0=51/2000, R0=sqrt(r0), R=159688/10^6>R0. For an admissible oriented (2,1) function, let f(z)=(z-a)(z-b)H(z) with H holomorphic and zero-free in the disk. Take a holomorphic log H. On the unit circle in the rescaled coordinate ζ, both |a/R0| and |b/R0| are at most R0<1. The periodic logarithm of f(R0 ζ)/ζ² differs by a constant from
L(ζ) + N(ζ),
where L(ζ)=log H(R0 ζ), N(ζ)=log(1-a/(R0 ζ))+log(1-b/(R0 ζ)).
The constant includes 2 log R0. N has a uniformly absolutely convergent negative Laurent expansion on |ζ|=1; this follows from |a/R0|,|b/R0|<1 and the ordinary logarithm power series. L is holomorphic on a disk of radius 1/R0>1. Equality of exponentials gives equality of the logs up to one constant on the connected circle. In particular no branch choice affects the positive derivative projection.

For |w|≤R0 define K_w(ζ)=R0 ζ/(ζ-w)^2. Write ⟨·⟩ for the normalized circle integral dθ/(2π). The geometric expansion
K_w(ζ)=R0 Σ_{j≥1} j w^(j-1) ζ^(-j)
converges uniformly absolutely for |ζ|=1. Hence ⟨K_w N⟩=0 and constants contribute zero. By Cauchy's derivative formula ⟨K_w L⟩=R0 L'(w). Since L'(w)=R0 H'(R0 w)/H(R0 w), we obtain exactly
r0 H'(R0 w)/H(R0 w) = ⟨K_w g⟩,
where g is the actual periodic logarithm, expressed on the circle. The identity includes w=0 and requires no division by w.

Let P denote the finite Laurent polynomial consisting of the constant, 2u_tr, and the target modes |n|≤4 with exp(n u_tr) expanded through degree 8, where u_tr contains the seven signed modes |n|≤3 (zero coefficient vanishes). The existing R88 estimates (conditional on actual strip map and target coefficient envelopes) give ||g-P||∞<.533, and the sum of absolute coefficients of the nonconstant part of P is <18. The constant may be chosen to match the actual logarithm; it contributes zero. The derivative kernel has exact L1 norm
⟨|K_w|⟩=R0/(1-|w|²)≤R/(1-R²).
Indeed |K_w| is R0/(1-|w|²) times the unit-circle Poisson kernel, whose average is 1. Thus the actual continuous residual contributes at most .533 R/(1-R²), without Bessel, Parseval, or summability of its Fourier coefficients.

For the polynomial, the contribution from modes j≥7 is at most 18 Σ_{j≥7} j R^j =18 R^7(7-6R)/(1-R)^2. This loose geometric bound is sufficient (using |w|≤R0≤R); the first six coefficients are bounded by the R88 integer convolution. Exact rational arithmetic gives the total error allowance <.0878, versus .091 in R88. The maximum finite recurrence before allowance is .712012636. With the new allowance the total is <.799812636<.8; using the exact rational allowance it is <.799762. Therefore the original strict .8 interface is restored, using the corrected R88 coefficient arrays. The comparison with .99 is unchanged.

R90CauchyProjection.lean formulates the exact positive kernel norm and its application to a continuous residual using the pinned Poisson formula. R90CauchyBudget.lean implements the scalar comparison and finite recurrence cap. check_r90_cauchy.py replays R88 before the new exact check. The remaining formal bridge is identification of the actual periodic logarithm on the circle with L+N, actual uniform approximation by P, and the equality of its positive derivative integral with the finite coefficient calculation. The classical argument above supplies this identification independently of a Fourier-Bessel theorem, but is not an independent review or a complete solution of Goldberg's conjecture.

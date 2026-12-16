# Rigidity reduction using the concrete modular function

This note records an analytic reduction of the existing rigidity targets. It does not assert kernel acceptance of the full rigidity theorem.

## 1. Saturation of the outer radius

Let S be an asymptotically extremal sequence in the exact counted class with r_n→1, a_n,b_n ordered by modulus, b_n nonnegative real after rotation, L_n=log|f'_n(0)|, and (1−r_n)L_n→π². Since 1−r_n→0 through positive numbers, L_n→+∞. Global degeneration gives a_n→0 and |b_n|→1. Both roots are eventually simple, and the radius class at s_n=|b_n| contains f_n, because all 1-points are among a_n and b_n.

Apply the sharp individual upper estimate at s_n. It yields limsup (1−s_n)L_n≤π². Since s_n≤r_n and L_n>0 eventually, liminf (1−s_n)L_n≥π². Thus (1−s_n)L_n→π², and division by (1−r_n)L_n gives (1−s_n)/(1−r_n)→1.

The exact sequence fields and these initial implications are implemented in Problem1bRigidityCore.lean. They do not assume convergence of either marked point.

## 2. Strict off-cusp growth gap, avoiding the Jacobi product

Write λ for the modular function on the upper half-plane and B(q)=1−λ(τ), q=exp(πiτ). Define the invariant height H(τ)=max(|log|λ||, |log|1−λ||, |log|λ|−log|1−λ||). The verified fundamental-domain estimate gives H(γτ)≤π Im(γτ)+C for γτ in the standard SL(2,Z) fundamental domain, and H(γτ)=H(τ).

Fix κ>0 and let τ=x+iy with |x|≤1−κ, y>0 small. Choose a modular matrix γ with bottom row (c,d) and γτ in the fundamental domain. Its height is

    Im(γτ)=y/((cx+d)²+c²y²).

If c=0, then |d|=1, and this equals y. If |c|≥2, this height is at most 1/(4y). If |c|=1 and d≠0, then |cx+d|≥κ, and the height is at most y/κ²≤1/(4y) when y≤κ/2.

In the last case, |c|=1 and d=0, the height equals Im(−1/τ). If it is ≤1/(4y), use the same height bound. If it is larger, then as y→0 the transformed height goes to infinity. The modular S transformation gives 1−λ(τ)=λ(−1/τ), which is bounded by 1 for transformed height sufficiently large, by the already verified cusp estimate. In particular its logarithmic modulus is nonpositive.

Combining the cases, for each κ>0 and all sufficiently small y,

    log|1−λ(x+iy)| ≤ π/(4y)+C   for |x|≤1−κ.

For any sequence q_n→ζ on the unit circle with ζ≠−1, take the branch x_n=arg(q_n)/π∈(−1,1) and y_n=−log|q_n|/π. Eventually |x_n|≤1−κ for some κ>0. Multiplying the preceding bound by 1−|q_n|≤πy_n gives

    limsup (1−|q_n|)log|B(q_n)|≤π²/4.

This is a nonsharp but strict gap. It is sufficient to force q_n→−1 whenever (1−|q_n|)log|B(q_n)|→π², using compactness of the closed unit disk and local boundedness of B. The stronger coefficient π²/m² for a rational pole cusp with denominator m is not required for this step.

Problem1bPhaseStrip.lean implements the strip inequality. The transfer to q-coordinates and the proof of boundary-profile rigidity must still be assembled and verified.

## 3. Remaining formal integration

The leading-limit proof uses the concrete nome function, and needs no product identity. The old release target for boundary rigidity, however, uses the logarithmic-series definition of B. A proof that the two definitions agree on the disk remains required before that exact target can be certified. Replacing it by a concrete modular target without recording the equivalence would change the release contract.

The bulk and inner profiles, the boundary profile, and the critical-point theorem still require their full locally uniform convergence proofs. Numerical evidence or a green leading-limit theorem alone does not certify these conclusions.

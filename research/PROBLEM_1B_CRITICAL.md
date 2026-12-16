# G11C/G12: critical-point rigidity and exact quadratic subclass

Status: mathematical arguments for review, based on the analytic Theorems A and B in PROBLEM_1B_SHARP.md. No claim of complete Lean verification or novelty. These statements are separate from A₂. The quadratic subclass result is unconditional and elementary.

## 1. Critical-point rigidity at the intermediate scale

Let f_n be asymptotically maximizing functions for the radius-restricted class, with r_n→1, |b_n|≤r_n and (1−r_n)log|f_n'(0)|→π². Rotate the variable so b_n>0. Write D_n=|f_n'(0)|, L_n=log D_n, δ_n=1−b_n. Denote by H_n a holomorphic logarithm of f_n(z)/z, with the removable value f_n'(0) at zero. Put h_n=(H_n−i Im H_n(0))/L_n. Theorem B proves h_n→h=(1−z)/(1+z) locally uniformly on D. All conclusions below are independent of the integer ambiguity in H_n.

**Theorem C.** For every fixed R∈(0,1), for sufficiently large n there is exactly one critical point c_n in the closed disk |z|≤R, counted with multiplicity. It is simple, and

    L_n c_n → 1/2,
    L_n f_n(c_n)/f_n'(0) → 1/(2e).

More strongly, the rescaled functions

    L_n f_n(w/L_n)/f_n'(0) → w exp(−2w)

locally uniformly on the w-plane (on expanding domains). Thus the critical point at scale 1/L_n is asymptotically universal, including its complex phase after the b_n rotation. Every other critical point escapes to the unit circle. This is a third spatial scale, distinct from the exponentially small inner 1-point scale and the boundary layer.

Proof. From the factorization f_n(z)=z exp H_n(z) we have exactly

    f_n'(z)=exp H_n(z) (1+z L_n h_n'(z)).

By local uniform convergence of holomorphic functions, h_n'→h'=−2/(1+z)^2 locally uniformly. Since h' has no zeros on the closed R-disk, there is m_R>0 such that |h_n'(z)|≥m_R throughout that disk for large n. At any critical point there, |z| L_n≤1/m_R. The rescaled analytic critical equation

    C_n(w)=1+w h_n'(w/L_n)=0

converges locally uniformly to 1−2w. Choose a fixed W>max(1/m_R,1). On |w|=W, the limit has strictly positive modulus; Rouché yields exactly one zero in |w|<W, counted with multiplicity. Equivalently, to avoid Rouché, use the contraction K_n(w)=w+C_n(w)/2: on the closed W-disk it converges uniformly to the constant 1/2 and its derivative converges uniformly to zero (by Cauchy on a larger disk). Thus it maps that disk strictly into itself and has Lipschitz constant below 1/2 for large n. Banach gives a unique fixed point, precisely a zero of C_n, which is simple because C_n'→−2 uniformly. For large n the inverse image of that disk lies inside |z|≤R, and every critical point in |z|≤R lies in that disk. The unique zero tends to 1/2 by uniform convergence and compactness. This proves the claimed classification on each compact subdisk, and the same c_n works for all fixed R by uniqueness on nested disks.

For bounded w, integrate h_n' along the straight segment from 0 to w/L_n:

    H_n(w/L_n)−H_n(0)
      = L_n [h_n(w/L_n)−h_n(0)]
      = w ∫₀¹ h_n'(t w/L_n) dt → −2w

uniformly on compact sets. Therefore

    L_n f_n(w/L_n)/f_n'(0)
      = w exp(H_n(w/L_n)−H_n(0)) → w exp(−2w).

Substituting w=L_n c_n→1/2 gives the critical value limit. No assumption of real symmetry of f_n is used.

**Corollary C1.** There are eventually no critical points in any compact subset of the boundary-layer domain Re w>0 after rescaling z=1−δ_n w. Indeed Theorem B gives convergence to B((1−w)/(1+w)). B is locally univalent on the punctured disk by its covering property, and has derivative −16 at 0. The Cayley map has nowhere vanishing derivative on the half-plane. Derivative convergence implies a positive uniform lower bound on the derivative norm on every compact subset. In particular

    δ_n f_n'(b_n) → −8.

This follows from the chain rule, since B'(0)=−16 and Q'(1)=−1/2. At the inner 1-point, the rescaling f_n(a_n w)→w similarly gives

    a_n f_n'(a_n) → 1.

The critical point scale is much larger than |a_n|: since a_n f_n'(0)→1, |c_n|/|a_n|→∞, and (1−r_n)L_n→π² implies |c_n|/(1−r_n)→1/(2π²).

## 2. Real subclass

All functions in the lower-bound construction of Theorem A are real-symmetric: f(conj z)=conj f(z). This follows from the real Taylor coefficients of the modular q-function and the chosen logarithmic perturbation, whose principal branch is conjugation-symmetric on the right half-plane. The upper bound applies to the whole complex class. Therefore for the real-symmetric supremum M_R(r), the same squeeze gives

    lim_{r↑1}(1−r) log M_R(r)=π².

The degeneration lemma also implies a uniform finite derivative bound on the double-1-point subclass (otherwise the two equal marked points would simultaneously tend to 0 and to the unit circle). Since the real quadratic witness already gives M(r)≥1/[r(1−r)] for r≥1/2, for all r sufficiently near 1 any exact maximizer, if taken using the fixed-radius attainment theorem, necessarily has two distinct simple 1-points. Thus the double-root case cannot be asymptotically extremal.

## 3. Exact quadratic subclass, including equality and r=1/2

Let P be a quadratic polynomial in the admissible class with its two 1-points a,b satisfying |a|,|b|≤r<1; equal points are permitted. Since P(0)=0 and P(a)=P(b)=1 with multiplicities, necessarily

    P(z)=z(a+b−z)/(ab),

where a,b≠0. The other zero is a+b. The admissibility conditions require |a+b|≥1 (it cannot be zero since P'(0)≠0). Conversely these conditions suffice, including a=b where the factorization of P−1 gives a double 1-point.

Set x=|a|, y=|b|. Then x+y≥1 and x,y≤r. In particular r≥1/2; no admissible quadratic exists below that threshold. For r≥1/2,

    |P'(0)|=|a+b|/(xy) ≤ 1/x+1/y.

Since x≥1−r and y≥1−x,

    1/x+1/y ≤ 1/x+1/(1−x) = 1/[x(1−x)].

On [1−r,r], (x−(1−r))(r−x)≥0 gives x(1−x)≥r(1−r). Therefore

    max |P'(0)| = 1/[r(1−r)]     (1/2≤r<1).

Equality forces y=1−x, then x∈{r,1−r}. Equality in the complex triangle inequality forces a and b to have the same phase. Thus, up to swapping a,b and a rotation of the argument, the unique quadratic maximizer is z(1−z)/(r(1−r)). At r=1/2 both 1-points coincide at 1/2 and the maximum is 4. If one imposes two distinct simple 1-points, the class at r=1/2 is empty; if one disallows a zero on the closed disk boundary, equality is unavailable, though the same supremum is approached for r>1/2 by taking a=r, b=1−r+ε with ε↓0 (and ε<2r−1). At r=1/2 under that stricter zero restriction the class is empty.

The quadratic result is an exact finite-radius extremal classification only within degree two. It is not a classification of all holomorphic maximizers. Indeed the full-class exponential asymptotic, if the sharp manuscript is accepted, greatly exceeds this quadratic value near 1.

## 4. Exact double-1-point subclass for every radius

Let h=h_{2,1} be the locally extremal covering function of Bergweiler and Eremenko, *Goldberg's constants* (2013), §6, Theorem 6.1 (p. 21 of the author's manuscript), with unique double zero at −μ and unique simple 1-point at μ. The published value is μ≈0.0252896. This theorem concerns the two marked points with multiplicities (2,1), and is independent of the conjecture A₂.

Let M_double(r) denote the derivative supremum when the two 1-points coincide. If f is in this subclass with 1-point a, apply the published subordination theorem to 1−f. There is a holomorphic ω:D→D such that

    f=1−h∘ω,   ω(0)=μ,  ω(a)=−μ.

The locations follow from uniqueness of the two relevant fibres. Set A(z)=(z−μ)/(1−μz), a disk automorphism. Then A∘ω fixes 0, and Schwarz gives

    2μ/(1+μ²)=|A(−μ)|≤|a|≤r.

Consequently the class is empty for r<d:=2μ/(1+μ²)≈0.05055. If r≥d, Schwarz at 0 gives

    |ω'(0)|/(1−μ²) ≤1,
    |f'(0)| ≤ (1−μ²)|h'(μ)|.

Equality is attained by ω(z)=(μ+ξ z)/(1+μ ξ z), |ξ|=1: this automorphism takes 0 to μ and a=−d/ξ to −μ, preserving the exact multiplicities and all fibre conditions. Conversely equality in Schwarz forces A∘ω(z)=ξ z, so these are precisely all maximizers. In particular for every r≥d,

    M_double(r)=(1−μ²)|h'(μ)|,

and the value is attained uniquely up to rotations of the argument. This is an exact finite-radius classification of the double-point branch, including the feasibility threshold. It is not a new proof of the published two-point subordination theorem, nor a proof that this branch dominates for any r in the unrestricted problem. Its bounded derivative is eventually strictly smaller than the quadratic lower bound for M(r), hence asymptotic maximizers must have two distinct simple 1-points.

## 5. Dependency and publication caution

Theorem C and its corollaries depend on the analytic proof of Theorem B. The local argument is rigorous using standard analytic tools; no numerics and no A₂ premise occur. The exact quadratic classification is independent of Theorems A/B. The real subclass and double-root exclusion follow from the lower construction and degeneration, respectively. Independent review and complete formalization of the main modular and normal-family inputs are still required before describing the broader results as kernel-certified.

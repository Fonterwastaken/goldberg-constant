# Problem 1b: analytic extensions (paper proofs)

These results concern the historical 2015 formulation, not A₂. The original unboundedness theorem does not depend on them. Neither the analytic extensions nor their priority have been independently reviewed or fully formalized.

## 1. Universal local scaling limit

Let f_n have exactly one simple zero at 0 and exactly two 1-points a_n,b_n in the open unit disk, counted with multiplicity and ordered by modulus. Assume |f_n'(0)| tends to infinity. The compactness and Rouché argument in PROBLEM_1B.md gives a_n→0, |b_n|→1 and f_n→infinity locally uniformly off 0.

Then the following stronger conclusions hold:

    a_n f_n'(0) → 1 (as a complex number);
    f_n(a_n w) → w locally uniformly in the w-plane.

Proof. The functions g_n(z)=z/f_n(z) extend across 0 to holomorphic zero-free functions, with g_n(0)=1/f_n'(0). For any fixed 0<R<1, the maximum principle and uniform divergence of f_n on |z|=R imply sup_{|z|≤R}|g_n(z)|→0. For sufficiently large n choose a holomorphic logarithm H_n=-log g_n on |z|<R; its real part is positive there. Write u_n=Re H_n. Because g_n(a_n)=a_n, u_n(a_n)=log(1/|a_n|). Harnack gives

    u_n(0) ≤ ((R+|a_n|)/(R-|a_n|)) log(1/|a_n|).

Schwarz's lemma applied to (H_n(z)-H_n(0))/(H_n(z)+conj(H_n(0))) yields

    |H_n(z)-H_n(0)| ≤ 2u_n(0)|z|/(R-|z|).

For any fixed T, the right side is o(1) uniformly at z=a_n w, |w|≤T, since x log(1/x)→0. The same holds at z=a_n. Hence H_n(a_n w)-H_n(a_n)→0 locally uniformly. By exact factorization,

    f_n(a_n w)=w exp(H_n(a_n w)-H_n(a_n)),
    a_n f_n'(0)=exp(H_n(0)-H_n(a_n)).

This establishes both assertions, including the phase, without using A₂ or a numerical approximation.

## 2. Quartic lower bound for the radius-restricted extremum

Define M(r) as the supremum of |f'(0)| over the full historical class with both 1-points in |z|≤r. The earlier quadratic lower bound is not sharp in order: it can be improved to

    M(r) ≥ (1+r)^4/[r(1-r)^4]  for sqrt(17)-4 ≤ r < 1.

In particular liminf_{r→1-}(1-r)^4 M(r) ≥ 16.

Proof. Consider F_C(z)=C z ((1-z)/(1+z))^4 for C>0. It is holomorphic in the open unit disk, has exactly one simple zero there, and F_C'(0)=C. Its 1-points are the roots of

    P_C(z)=C z(1-z)^4-(1+z)^4.

There are no roots on |z|=1: at z=1 or -1 this follows directly; elsewhere (1-z)/(1+z) is nonzero purely imaginary, so its fourth power is strictly positive real. If F_C(z)=1 on that circle, then z would be positive real, hence z=1, a contradiction.

The argument principle (or local Rouché stability) makes the number of roots in |z|<1 constant on C>0. To compute it, let t=C^(1/4) approach 0 through positive values and put z=-1+t w. Then

    t^(-4) P_C(-1+t w)=(-1+t w)(2-t w)^4-w^4 → -16-w^4.

The four limiting roots are simple, namely 2 exp(i(pi/4+k*pi/2)), k=0,1,2,3. Rouché on four disjoint small circles gives one root w_j(t) approaching each. Exactly two limiting roots have positive real part, and exactly two have negative real part. Since

    |-1+t w_j(t)|^2=1-2t Re(w_j(t))+t^2 |w_j(t)|^2,

the first pair is strictly inside the disk for sufficiently small t and the second strictly outside. The fifth root is outside |z|≤2 for sufficiently small C: on |z|=2, |(1+z)^4|≥1 and |C z(1-z)^4|≤162 C, so Rouché counts exactly four roots there, all already accounted for. Thus every C>0 gives exactly two 1-points counted with multiplicity.

For x∈(0,1), q(x)=x((1-x)/(1+x))^4 has logarithmic derivative 1/x-8/(1-x^2), positive up to r0=sqrt(17)-4 and negative after r0. Set C=1/q(r) for r≥r0. Then F_C(r)=1. If r>r0, strict monotonicity and continuity produce a second positive root in (0,r0); both are simple. If r=r0, the root at r0 has at least multiplicity two, hence exactly two by the established root count. There are no other 1-points in the disk. Both 1-points lie in |z|≤r. The derivative C gives the claimed inequality and the limit follows from (1+r)^4/r→16.

## 3. Limits of this result

The quartic lower bound alone does not establish a matching upper bound or the extremizer for M(r). Section 5 establishes the stronger exponential growth scale, but not a sharp coefficient or an exact extremizer. The original unrestricted problem is already decided by the elementary quadratic witness. The new statements should not be advertised as independently verified or as priority claims.

## 4. Audit checklist

* Exact root count is with multiplicity; no numerical root count is used.
* The pole of F_C at -1 lies on the boundary, permitted by the original open disk condition.
* The phase of the scaling limit follows from a holomorphic logarithm, not only Harnack's estimate for the modulus.
* C>0 homotopy does not include C=0, where boundary roots do occur. Small positive C is used to initialize the count.
* The lower bound is for r≥r0 and does not claim existence below r0.

## 5. Stronger theorem: exact exponential growth scale

For the radius-restricted extremum, as r→1 from below,

    log M(r) = Theta(1/(1-r)),
    liminf (1-r) log M(r) ≥ 2π.

In particular the quartic lower bound in Section 2 is very far from the true growth scale. The statement here does not identify a sharp coefficient or prove existence of a limit. All arguments below are paper proofs, not a Lean certificate.

### Lower bound via a controlled exponential family

Fix β>0 and A with β²<A<β²+π². Let w0=√A−β>0 and

    H(w)=(w+β)-A/(w+β),
    w_s(z)=s(1-z)/(1+z),
    F_s(z)=z exp(H(w_s(z))),  s>0.

The Cayley transformation w_s maps the open disk bijectively to Re w>0; the possible pole of H lies outside its image. Thus F_s is holomorphic in the disk, with exactly one simple zero at 0, and F_s'(0)=exp(H(s)).

Claim: for all sufficiently large s, F_s has exactly two simple 1-points, one in a fixed compact subdisk and the other at b_s=(s-v_s)/(s+v_s) with v_s real, v_s→w0.

On Re w≥0 write u=w+β. Since Re H=Re u (1-A/|u|²), exp(H)=1 requires |u|²=A; there H=2i Im u. The latter has imaginary modulus ≤2√(A−β²)<2π, so exp(H)=1 iff H=0 iff w=w0. This zero is simple because H'(w0)=2. Also for sufficiently large fixed W>w0, Re H(w)≥β/2 whenever Re w≥0 and |w|≥W (choose W≥β+√(2A)).

Choose ρ with exp(−β/2)<ρ<1. On |z|≤ρ, Re w_s(z)≥s(1−ρ)/(1+ρ). Consequently Re H(w_s(z))→+∞ uniformly there. In particular |F_s|>1 on |z|=ρ for large s, so Rouché gives exactly one 1-point in |z|<ρ, counted with multiplicity. On |z|≥ρ and |w_s(z)|≥W there are none, since |F_s(z)|≥ρ exp(β/2)>1.

On the bounded right half-disk Q={Re w>0, |w|<W}, set

    G_s(w)=((s-w)/(s+w)) exp(H(w))−1.

This converges uniformly on the closure of Q to exp(H(w))−1, which has exactly one simple interior zero and no boundary zeros. The functions are holomorphic in a neighborhood of the closure for large s. Rouché on its piecewise smooth boundary gives exactly one zero v_s in Q; the same argument on small circles around w0 gives v_s→w0. Conjugation symmetry and uniqueness give v_s real, and positivity follows from Q. The preimage b_s is real positive for large s. The entire inverse image of Q lies in |z|>ρ for sufficiently large s, because z=(s-w)/(s+w)→1 uniformly for bounded w. These regions exhaust the possible 1-points. Thus F_s is admissible and its two 1-points are both simple.

For any η in (0,1) and r near 1 set s=(1−η)w0(1+r)/(1-r). Then s→∞ and v_s≥(1−η)w0 for sufficiently large s, so b_s≤r. The compact 1-point also lies in |z|≤r. Therefore

    (1-r) log M(r) ≥ (1-r) H(s) → 2(1−η)w0.

Let η↓0. Finally let β↓0 and A approach π² subject to β²<A<β²+π². This gives liminf (1-r) log M(r)≥2π. All counts used above are exact analytic counts, not numerical experiments.

### Upper bound via a diameter disk and hyperbolic distortion

Write a,b for the two 1-points in increasing modulus. The degeneration theorem in PROBLEM_1B.md implies that there is an absolute finite D0>1 such that, whenever |f'(0)|>D0, one has |a|<1/8, |b|>3/4, and |f|>1 on |z|=3/4. Indeed any failure for arbitrarily large derivatives would yield a sequence contradicting that theorem. The last condition and the maximum principle applied to g=z/f(z) imply |g|<1 on |z|≤3/4. Hence U=log|f/z| is positive harmonic on this disk, with U(0)=log|f'(0)|.

Rotate the argument so b=s∈(3/4,1), and put δ=1−s, z0=1/2, z1=s−δ/4. The local function

    J(w)=f(s+(δ/2)w)

is holomorphic and zero-free on |w|<1 and has precisely one 1-point, at 0. There is a uniform finite C0≥1 with |J(−1/2)|≤C0 for all such J: on the punctured disk Montel gives a spherical subsequential limit. A limit identically infinity is impossible by Rouché on any fixed concentric circle (J has zero zeros and J−1 exactly one), and a finite limit is holomorphic by the maximum principle or Hurwitz. Convergence on an enclosing circle extends inside by the maximum principle, proving local boundedness. Alternatively an explicit, very large bound follows from the Hempel–Jenkins estimate on the annulus 1/4<|w|<1: C0=exp(K(exp(π²/log 4)−1)), as in the earlier annular argument.

Consider the open disk E having [c,s] as a diameter, where c=1/4. It lies in the unit disk, excludes 0 and a by |z|>c, and excludes b=s on its boundary. Hence f:E→Ω=C minus {0,1}. Both z0 and z1 lie on the real diameter and z1>z0. In curvature −1 normalization the Möbius map (z−c)/(s−z) to the right half-plane gives

    exp d_E(z0,z1) = ((z1−c)(s−z0))/((s−z1)(z0−c)) ≤ 6/δ.

Use Schwarz–Pick and the Hempel–Jenkins lower density bound λ_Ω(w)≥1/(|w|(K+|log|w||)), K=Γ(1/4)^4/(4π²). Reference: S.-A. Kim, J. Ma, W. Ma, Estimates of the hyperbolic metric on the twice punctured plane, Ann. Acad. Sci. Fenn. Math. 40 (2015), 875–887, equation (1.3), curvature −1; https://www.acadsci.fi/mathematica/Vol40/vol40pp875-887.pdf .

The increasing function Ψ(t)=sign(log t) log(1+|log t|/K) has derivative 1/[t(K+|log t|)]. Integration along paths gives |Ψ(|x|)−Ψ(|y|)|≤d_Ω(x,y). Since |f(z1)|≤C0, this implies

    log|f(z0)| ≤ (K+log C0) exp d_E(z0,z1)−K
                ≤ 6(K+log C0)/δ

when |f(z0)|≥1; the weaker last bound holds trivially otherwise. Harnack on |z|<3/4, evaluated at z0=1/2, gives

    log|f'(0)|=U(0)≤5 U(z0)
                      ≤30(K+log C0)/δ+5 log 2.

For the constrained class s=|b|≤r, δ≥1−r. Functions with |f'(0)|≤D0 are harmless. Thus log M(r)≤C/(1−r) for an absolute finite constant C and all r sufficiently near 1. In fact limsup (1−r) log M(r)≤30(K+log C0). Together with the lower construction this proves the claimed growth scale.

### Remaining sharp problem

Neither the existence nor the value of lim (1−r) log M(r) is established. Optimizing the exponential coefficient and characterizing the exact maximizing functions remain separate research questions. The original historical 1b has already been answered independently of these refinements. No claim of independent originality review is made.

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

The lower bound does not establish a matching upper bound, the sharp asymptotic, or the extremizer for M(r). Those are a different restricted optimization problem. The original unrestricted problem is already decided by the elementary quadratic witness. The new statements should not be advertised as independently verified or as priority claims.

## 4. Audit checklist

* Exact root count is with multiplicity; no numerical root count is used.
* The pole of F_C at -1 lies on the boundary, permitted by the original open disk condition.
* The phase of the scaling limit follows from a holomorphic logarithm, not only Harnack's estimate for the modulus.
* C>0 homotopy does not include C=0, where boundary roots do occur. Small positive C is used to initialize the count.
* The lower bound is for r≥r0 and does not claim existence below r0.

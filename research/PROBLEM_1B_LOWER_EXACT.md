# Lower-family root counting without real symmetry or Rouché

This note supplies the remaining analytic assembly of the lower construction. It is not a Lean certificate: the new source files implement the profile, local zero stability and coordinate geometry, but the complete lower-family membership theorem and final limit are not yet kernel-certified.

Let K=π², choose 0<v<1 and 0<η<1, put β=(1−v)/2 and ε=(1−v)/(2 log(1+v)). On the closed right half-plane put T(w)=w+β+ε Log(1+w), Q(T)=(1−T)/(1+T), J(w)=B(Q(T(w))). Here B is the actual modular nome function. T has positive real part, since |1+w|≥1, and is analytic in a neighborhood of each point of the closed half-plane. The sign of Im Log(1+w) is the sign of Im w, so T(w)=1 implies w is real; on [0,∞) T is strictly increasing with T(v)=1. Consequently J is holomorphic near each point of the closed half-plane, zero-free there, and has exactly one 1-point, v. Moreover J'(v)=8(1+ε/(1+v))≠0. The already certified uniform modular growth gives log|J(w)|=(K/2) Re T(w)+O(1) whenever Re T is large. As |1+w|²≥1+|w|², Re T(w)→∞ uniformly as |w|→∞, Re w≥0. For real s→∞, log|J(s)|≥Ks/2−C for a constant C.

Set Z_s(w)=(s−w)/(s+w), W_s(z)=s(1−z)/(1+z), and f_s(z)=z J(W_s(z)). They are mutually inverse Cayley coordinates between the disk and open right half-plane. f_s is holomorphic, has exactly one simple zero at 0, and f_s'(0)=J(s).

## Inner point

On |z|≤3/4, Re W_s(z)=s(1−|z|²)/|1+z|²≥s/7. Thus g_s(z)=1/J(W_s(z)) tends uniformly to 0 on this disk, with no zeros. On |z|≤1/2, Cauchy's derivative estimate (using disks of radius 1/4) gives sup |g_s'|→0. For all sufficiently large s, g_s maps the closed half-disk strictly into itself and has derivative norm ≤1/2 there. Banach gives exactly one fixed point a_s in |z|<1/2, which corresponds to a simple 1-point of f_s since f_s−1=(z−g_s)/g_s.

## Outer point

Every 1-point of f_s with |z|≥1/2 satisfies |J(W_s(z))|=1/|z|≤2. Uniform escape of J implies |w|=|W_s(z)|≤W for some fixed finite W. In the closed half-disk K_W={Re w≥0, |w|≤W}, consider G_s(w)=Z_s(w)J(w)−1. Since |Z_s(w)−1|≤2|w|/s there, G_s→J−1 uniformly on K_W and locally uniformly on the open right half-plane.

Choose an arbitrary small d>0 with d<min(v/2,ηv/2) and with |J'(w)−J'(v)|≤|J'(v)|/4 on the closed disk |w−v|≤d. Local uniform convergence of derivatives gives |G_s'(w)−J'(v)|≤|J'(v)|/2 there for large s, and |G_s(v)|/|J'(v)|<d/2. Hence the map k_s(y)=y−G_s(v+y)/J'(v) is a contraction of the closed d-disk into its interior. Its unique fixed point gives a unique simple zero w_s of G_s in that disk. Outside the open d-disk and inside K_W, |J−1| has a strictly positive minimum on the compact complement, unless that complement is empty. Uniform convergence excludes any other zero there. Therefore b_s=Z_s(w_s) is the sole outer 1-point. Since |Z_s(w_s)−1|≤2(v+d)/s, eventually |b_s|>1/2. Simplicity transfers by the chain rule G_s=f_s∘Z_s−1. This proves exact global counting, not merely a local root approximation. It also proves w_s→v.

## Radius and asymptotic

For large s>v, the exact difference identity

    Z_s(w)−Z_s(v)=−2s(w−v)/((s+w)(s+v))

and |s+w|≥s on the closed half-plane give

    |Z_s(w)|≤(s−v)/(s+v)+2|w−v|/(s+v).

For s=(1−η)v(1+r)/(1−r) and |w_s−v|≤ηv/2 this implies |b_s|≤r, since (1−r)s=(1−η)v(1+r) and r≥0. The inner point is also within r for r>1/2. Thus for r near 1 the actual counted class contains f_s. The derivative estimate is

    (1−r)log|f_s'(0)| ≥ (K/2)(1−η)v(1+r)−C(1−r).

Taking the lower limit and then η→0 and v→1 gives the sharp lower coefficient K. In conjunction with the analytic upper bound this proves the proposed equality at the paper level.

## Numerical sanity check (not a proof)

55-digit arithmetic with v=0.98, η=0.01, theta q-expansion and modular inversion for large s. The target coefficient for these fixed parameters is π²(1−η)v=9.57549018993689573. The outer-root residual is that of the finite-precision numerical evaluation, not a certified interval bound.

| r | (1−r)log|f_s'(0)| | computed |b_s| | |G_s(w_s)| (approx.) | b_s within r |
|---|---:|---:|---:|---|
| .9 | 8.8369211706607 | .89772338899395 | 0 at displayed precision | yes |
| .95 | 9.2109885053197 | .94918167898929 | 4.078e−56 | yes |
| .98 | 9.431538653666 | .9797481554555 | 6.117e−56 | yes |
| .99 | 9.5041010167689 | .98988655785344 | 3.059e−56 | yes |
| .999 | 9.5685252731213 | .99898977488229 | 4.078e−56 | yes |
| .9999 | 9.5748104087354 | .99989898865812 | 7.137e−56 | yes |

No numerical residual establishes root exhaustion; that is the purpose of the analytic contraction and compactness argument above.

## Formal status

Problem1bLowerProfile.lean implements the actual J profile. Problem1bStableZero.lean implements a general simple-zero stability theorem by contraction. Problem1bLowerGeometry.lean implements inverse coordinates, inner disk estimate, and the outer-radius inequality without real symmetry. These new modules are awaiting CI. The complete lower family assembly, final unconditional limit, and rigidity/critical-rigidity certification remain outstanding. No claim of full Lean verification or novelty is made.

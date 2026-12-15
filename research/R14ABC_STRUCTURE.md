# R14ABC — critical-point rigidity and a smaller G8 search

Status: partial analytic proof draft, not independently reviewed or fully formalized. The previous R3/R7/R9/R14 geometry, radius and monodromy reductions are inputs. Full G8 elimination and the uniform contraction 0.9755 remain open. No priority claim. The arithmetic scripts check numerical implications, not the analytic premises.

## 1. Cyclic strip rigidity (G8 and G1)

Let gamma be the outer simple geodesic, length ell, and L the translation length of its target monodromy W. The source and target cyclic covers have conformal coordinates with period 1 and strips |Im w|<h_s=pi/(2 ell), |Im v|<h_t=pi/(2 L). The lifted holomorphic map F satisfies F(w+1)=F(w)+1. Expand
 F(w)=w+c+sum_{n != 0} a_n exp(2 pi i n w).
Set epsilon=h_t-h_s>=0. The mean of Im F(x+iy) is y+Im c, so |Im c|<=epsilon. For 0<h'<h_s the nonnegative boundary deficits h_t-Im F(x+ih') and h_t+Im F(x-ih') have means m_+=h_t-h'-Im c and m_-=h_t-h'+Im c. Each nonconstant Fourier coefficient of either deficit has absolute value at most its mean. For n>0 the Im F coefficients at these heights are
 U_+=(a_n exp(-s)-conj(a_-n)exp(s))/(2i),
 U_-=(a_n exp(s)-conj(a_-n)exp(-s))/(2i), s=2 pi n h'.
Solving these two equations, applying the triangle inequality and then h'->h_s gives
 |a_n|+|a_-n| <= 2 epsilon/sinh(n pi^2/ell).
Therefore
 |F'(x)-1| <= 4 pi epsilon sum_{n>=1} n/sinh(n pi^2/ell),
 |Im F(x)| <= epsilon*(1+2 sum_{n>=1}1/sinh(n pi^2/ell)).
For G8 use L=2 acosh(5), ell<47/10, epsilon<17/2000, exp(pi^2/ell)>8. The sums are bounded respectively by 1024/3087 and 128/441 using 1/sinh(ns)<=2 exp(-ns)/(1-exp(-2s)) and geometric series. The exact rational script gives |F'-1|<1/25 and |Im F|<27/2000. For G1, L=2 acosh(3), ell<17/4, epsilon<77/1000, exp(pi^2/ell)>10, and |F'-1|<1/4.

In the target strip the perpendicular distance to the axis is asinh(|tan(L Im F)|). In G8 it is <1/15, by tan u<=u/(1-u^2/2) for the small positive arguments here. R13's squared maximal cusp heights on the target axis are at most 3/2 (A) and 6 (B or infinity). Since exp(2/15)<7/6 and log height is 1-Lipschitz, on f(gamma) the squared height caps improve to 7/4 and 7 respectively. Also the hyperbolic derivative on gamma is (L/ell)|F'|/cos(L Im F)>0.936. This last lower bound does NOT prove the required upper contraction.

## 2. Critical multiplicity in the core

The homotopy F_t(x)=(1-t)F(x)+t(x+Re c), t in [0,1], stays in the target strip, respects the period and has nonvanishing x derivative by section 1. Projection to the value plane minus {0,1} is a regular homotopy from f(gamma) to the target geodesic. Thus their tangent rotation indices agree.

For clarity, the index is computed using the modular lambda uniformization of the thrice punctured sphere. Its Farey ideal triangles are mapped conformally to alternating upper/lower half-planes, with cusps infinity,0,1 corresponding to values 0,1,infinity, and other rational cusp classes determined modulo 2. This follows by reflection from the fundamental ideal triangle (0,1,infinity), which maps to the upper half-plane (e.g. the expansion at infinity). See the standard modular lambda construction and Bergweiler–Eremenko, Goldberg's constants, arXiv:1111.2296, Corollary 5.2 and Fig. 2.

For G8 the monodromy matrix is [13,-10;4,-3], up to conjugacy; its axis is the semicircle center 2, radius squared 3/2. One period has the following successive transverse edge crossings (x,y^2; edge; real interval of lambda):
 4/5,3/50; (1/2,1); (-infinity,0)
 5/6,5/36; (0,1); (1,infinity)
 1,1/2; vertical 1; (-infinity,0)
 2,3/2; vertical 2; (0,1)
 3,1/2; vertical 3; (-infinity,0)
 19/6,5/36; (3,4); (1,infinity)
 16/5,3/50; (3,7/2); (-infinity,0).
The last crossing is W applied to the first. The intervening convex triangles are (0,1/2,1), (0,1,infinity), (1,2,infinity), (2,3,infinity), (3,4,infinity), (3,7/2,4). The first maps to the lower half-plane, and the others alternate. A simple arc in an open half-plane joining distinct real endpoints has total tangent turn +pi when normalized to vertical tangents at the endpoints if it goes right-to-left above the axis or left-to-right below it. This follows from the Jordan turning theorem applied to the arc closed with a real segment, and smoothing the two corners. The analogous reversed orders give -pi. At transverse crossings tangent directions may be normalized consistently by a local regular deformation, preserving the total rotation index. All six arcs contribute +pi, hence index 3.

For G1 use [7,-4;2,-1], axis center 2 radius squared 2. Successive crossings are (x,y^2)=(2/3,2/9),(1,1),(2,2),(3,1),(10/3,2/9). Edges (0,1), vertical 1, vertical 2, vertical 3, (3,4); intervals (1,infinity), (-infinity,0), (0,1), (-infinity,0), (1,infinity). First arc upper, then alternating. Four positive half-turns give index 2. The exact script checks the axis/edge incidences and orders; the triangle and turning argument is analytic.

Since gamma is a positively oriented smooth Jordan curve in the filled disk, and f' has no zeros on gamma, the argument principle for f' gives rot(f(gamma))=1+number of zeros of f' in the bounded Jordan interior U counted with multiplicity. Therefore G8 has exactly two critical multiplicities in U, G1 exactly one. This statement does not assert that U contains the entire circle of marked radius, nor does it exclude additional critical points outside U for arbitrary admissible functions.

## 3. Variational support restriction for all-simple minimizers

Suppose f is a radius minimizer in a fixed all-simple profile, radius r>0, active marked points p with |p|=r. We derive a common finite set of nonnegative weights on the active points.

At any critical point d of order m>=1 (it is not marked), choose a small disk around d containing no marks and no other critical points. For 1<=j<=m and arbitrary complex c set P(z)=c/(z-d)^j, choose a smooth real cutoff chi supported in this disk and equal to one near d, and set g_t=f+t chi f'P for real t sufficiently small. Near d the perturbation is holomorphic (f'P extends); on the transition annulus f' is nonzero, hence g_t is quasiregular for small t; elsewhere it is f. No marked value changes or appears in the compact support for small t. Stoilow factorization straightens g_t by a disk quasiconformal homeomorphism psi_t, with normalized choice and psi_0=id. The Beltrami coefficient is differentiable at zero in L-infinity with derivative bar-partial(chi P) on the transition, zero elsewhere. Use the classical Ahlfors–Bers differentiable dependence theorem (for the normalized disk solution, extend by reflection). Its infinitesimal solution is tangent to the boundary, and any two such solutions differ by an infinitesimal disk automorphism. More explicitly
 V(z)=(chi(z)-1)P(z)+z^2 conj(P(1/conj(z)))
is smooth in D (removable terms at d and 0), has the same bar-partial derivative and is tangent on the unit circle. The difference is holomorphic and tangent on the circle; reflection, or Fourier coefficients on the circle, gives the usual three-real-dimensional automorphism vector fields. By postcomposing psi_t with a suitable disk automorphism, V itself is realizable as the first-order motion of the marked points. The resulting holomorphic map h_t=g_t composed with psi_t^{-1} remains admissible with unchanged simple fiber counts. Any finite sum of these variations at different critical points and different j can be realized by adding the perturbations before straightening, plus automorphisms.

At a minimum no such first-order velocity strictly decreases all active squared radii. By separation of a linear subspace from the open negative orthant, there exist common weights lambda_p>=0, sum lambda_p=1, annihilating the real radial velocity vector of every variation. This applies to the whole finite-dimensional space of active radial vectors, even if the collection of critical points is infinite. Disk automorphism velocities u-conj(u)z^2 give sum lambda_p p=0. Let k be the number of positive-weight support points (k>=2). For the variations at d, annihilation for all complex c and all j gives Q(d)=Q'(d)=...=Q^(m-1)(d)=0, where
 Q(d)=sum_p lambda_p [conj(p)/(p-d)-r^2 conj(p)^2/(1-d conj(p))].
Indeed at p the cutoff is zero; take the real part of conj(p)V(p), and conjugate the second term to collect c. Differentiating Q gives the higher-pole conditions, up to factorials.

Put u=p/r, t=d/r, and G(t)=sum lambda_p(1+t conj(u))/(1-t conj(u)). Then
 Q(rt)=[G(t)-G(r^2 t)]/(2t^2),
with the removable extension at zero, using sum lambda_p conj(u)=0. For |t|>=1 (except poles, which are marked and cannot be critical) and |d|<1, Re G(t)<=0 while Re G(r^2 t)>0. Thus every critical point of the minimizer lies strictly in |d|<r. On the unit disk B(t)=(G(t)-1)/(G(t)+1) is a nonconstant rational finite Blaschke product of degree at most k, has a zero of order at least 2 at zero, and extends across the circle (including the simple poles of G, where B=1). This follows from positive real part inside and purely imaginary boundary values elsewhere. Rouche on |t|=1 gives at most k zeros of B(t)-B(r^2 t), counting multiplicity; the first factor has modulus 1 on the circle and the second <1. Dividing by t^2, the other analytic nonvanishing denominators in the relation with Q do not change the remaining zero count. Hence the total critical multiplicity in D is <=k-2. No extension of f across its original boundary was assumed.

Combine with section 2: in any G8 minimizing counterexample, k>=4, hence at least four distinct marked points are on |z|=r. If k=4 there are exactly two critical multiplicities in the entire disk; if k=5 there are two or three. In G1, k=3 and there is exactly one critical multiplicity in D. Thus all three marks of a G1 minimizer must be on |z|=r. Combined with R12's secondary minimizer, the singleton-nonescaping type B (singleton at zero) is excluded, without any real-symmetry assumption. The both-escaping G1 case is still open. These conclusions use the previous minimizer-existence and length/word gates; they are not claims of unconditional closure.

## 4. R14A: explicit compact parameter domain

The marked disk itself, without any Fenchel–Nielsen coordinates, specifies the conformal source surface. Restrict to minimizers, as above. Rotate one of four active points to positive real r, list the other three by angles, and allow the remaining mark anywhere in the closed radius-r disk. There are finitely many label/order charts, each with at most six real variables (r, three angles, two coordinates of the last point). If all five are active only five real variables suffice. The support weights satisfy the three linear normalization/barycenter equations; at k>=4 distinct circle points the rank is 3, leaving at most k-3 weight variables, which constrain candidate critical locations by Q. These weights are auxiliary, not conformal moduli.

One explicit separation bound follows from R14. Let delta be the closest marked pair distance; center Euclidean circles at one member a and sort the five distances 0=d1<d2=delta<=...<=d5<=2r<0.051. Put d6=0.97, so the disk of that radius about a lies in D. The round annuli d_j<|z-a|<d_(j+1), j=2,3,4,5, have a core loop enclosing j marks whenever nonempty. Their moduli and the cyclic-cover inequality give log(d_(j+1)/d_j)<=2 pi^2/b_j, where b_j is the associated simple geodesic length; empty annuli have log ratio zero. Internal lengths exceed 0.3 by R14 and the outer length exceeds 4.5. Summing gives log(0.97/delta)<205, so delta>0.97 exp(-205)>exp(-206)>10^-90. Hence the minimizer search lies in a finite union of compact separated Euclidean parameter domains (include the closed cutoff inequalities). This is an explicit dimension reduction, not a practical interval cover: the separation constant is very small, and a certified uniformization algorithm with useful enclosures is still missing.

## 5. R14B: improved Clark aggregation

Use the height caps C=7/4 for A and C=7 for B. R13 gives a pointwise squared derivative deficit at least 4 exp(-D)/(C cosh^4 R) for each pair of distinct source cusp lifts aligned to the same target cusp lift. Exact arithmetic shows:
- an A-pair D<=2.5, R<=0.8 yields deficit >0.05864;
- a B-pair D<=1.5, R<=0.6 yields deficit >0.06456;
both beat 1-0.9755^2. One anchored A-pair D<=1.5, R<=0.5 or D<=2.1, R<=0.25 gives integrated image length <4.578923 or <4.580616, respectively, below L.
For a fixed target lift eta one may add contributions of distinct unordered pairs by Clark variance. For different target lifts use a maximum, NOT a sum.

check_clark_boxes.py implements a rational sufficient box certificate. Each record must give a common target lift identifier, two canonical distinct source lift identifiers, uniform upper bounds D and R at an anchor parameter in [a,b] on the common lifted outer axis, and the cap C. On t in [u,v] the distance bound is R+T max(|u-b|,|v-a|) with T=4.7. Sum the pair lower bounds within each target group and take the maximum across groups; duplicates are rejected. Since sqrt(1-E)<=1-E/2, a lower Darboux sum I for the normalized integral yields image length <=T*(1-I/2). Fractions and Taylor remainder bounds round the integral downward. The synthetic example passes only when its two pair records are assigned to the same target lift; individually or with different lift IDs the certificate fails to exclude. This is a test of arithmetic and group logic, not a realized source surface. No actual geometry box has been certified by that example. The uniform geometric input bounds must be proved separately. The script does not generate them or cover moduli.

## 6. R14C: new independent critical-distance exclusions

For any holomorphic disk map g, its hyperbolic derivative satisfies
 ||dg(z)|| <= product_i tanh(d_D(z,c_i))
for any finite list of its critical points counted up to multiplicity. Proof: u=log||dg|| solves Delta u=rho_D^2(exp(2u)-1) away from critical points. The centered square map gives the model u_i=log tanh d_D(z,c_i) with the same equation. For v=sum u_i, Delta v<=rho_D^2(exp(2v)-1), because sum(1-a_i)>=1-product a_i for a_i in [0,1]. On the positive set of u-v its Laplacian is nonnegative, the logarithmic singularities cancel or tend to minus infinity at criticals, and limsup at the disk boundary is <=0 because u<=0 and each u_i tends uniformly to 0. The maximum principle (with removable singularities where necessary) gives u<=v. A constant map is immediate. Apply this to the universal-cover lift of f.

For a critical point at perpendicular distance D from gamma in the source, choose a lift with nearest foot at x0 on the lifted axis; along the axis cosh d(x(s),c)=cosh D cosh s. Set a=sech^2 D. Then
 ||df|| <= sqrt(1-a sech^2 s)<=1-(a/2)sech^2 s-(a^2/8)sech^4 s.
Integrate both directions on an axis period centered at the foot and extend the nonnegative upper integrand to T/2:
 length(f(gamma)) <= T-a*tanh(T/2)-(a^2/4)J(tanh(T/2)), J(t)=t-t^3/3.
The exact script shows D<=87/50=1.74 is impossible in G8. The distance here is the distance from a critical point to the closed geodesic in the punctured surface, with a shortest lifted perpendicular (or use limits of infima).

There are at least two critical multiplicities. For each of two critical points (allow repetition up to multiplicity), take a nearest perpendicular lift and its next-nearest cyclic translate relative to each axis position. Denote the absolute nearest axial coordinate by |s_i|<=ell/2. The four factors in the product inequality yield by AM-GM an upper bound (1-U)(1-V), U=(u1+u2)/2, V=(v1+v2)/2, where u_i=a_i sech^2 s_i, v_i=a_i sech^2(ell-|s_i|). For a repeated critical, each of the two distinct translates is used up to its multiplicity; distinct marked critical points have disjoint deck orbits. By the one-point exclusion each a_i<0.13; hence deficit >= U+0.87 V. Integrating a full period gives
 length(f(gamma)) <= ell-(a1+a2)[0.13*tanh(ell/2)+0.87*tanh(ell)].
Using ell<=T and ell>=L, the exact checker shows both D_i<=2.1 are impossible. Thus every critical is at distance >1.74 and at least one of the two core critical multiplicities must be at distance >2.1. No bound in the opposite direction sufficient to force a contradiction for all G8 minimizers has been found.

## 7. Remaining gap

R14A reduces the minimizer search to explicit separated domains of at most six real coordinates. R14B improves the cusp caps and provides a conditional rational box checker. R14C proves new sufficient geometric exclusions and a necessary critical-distance obstruction, but does NOT certify a cover of the remaining domain. Neither an explicit global uniform Clark deficit nor a universal critical-distance contradiction has been proved. G8 and the full Goldberg conjecture remain open. The proposed global lower bound remains 0.009885. R14ABC's Lean module is limited to elementary algebra; it is not a formalization of this proof note. Do not equate arithmetic tests or a successful Lean build with full proof or priority.

References: Bergweiler–Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), arXiv:1111.2296; standard modular lambda uniformization and Farey tessellation; Ahlfors–Bers, Riemann's mapping theorem for variable metrics, Ann. of Math. 72 (1960), 385–404; R9–R14 for prior geometric hypotheses and Clark variance. No independent review has been obtained.

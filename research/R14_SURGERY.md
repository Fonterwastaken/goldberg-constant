# R14 — quantitative removal of short same-label cuffs by quasiconformal surgery

Status: analytic proof draft, not independently reviewed or fully formalized. This proves an explicit nondegeneration condition **conditional on the earlier R3/R7/R9 analytic reductions**, not full G8 elimination. The numerical comparisons are exact. No uniform contraction below 0.9755 is asserted.

## 1. Localization of deep finite-cusp preimages

Assume a potential G8 counterexample, after swapping labels so three simple zeros are of type A and two simple 1-points are of type B. All marked points have modulus <=r0=51/2000=0.0255. By R9 the outer geodesic gamma has length <4.7, and by R5 its target word is A²BAB. Write U for the bounded Jordan interior of gamma in the unit disk, including the marked points. Use the cusp height functions H_v, v=0,1,infinity, defined as the maxima over all target cusp lifts with standard horocycle length 2, as in R13.

R13 shows H_0(f)<=sqrt(3) and H_1(f)<=sqrt(12) on gamma. H_v is subharmonic and extends at the other finite cusp by zero. Near its own finite cusp v, in a local conformal coordinate q vanishing at v, it equals (1/pi)*log(1/|q|) for sufficiently deep points: the relevant normalized height tends to infinity, and all other lifts are bounded by its reciprocal. Since the source marked points are simple, the function
 u_v(z)=H_v(f(z))-(1/pi)*sum_{p in f^-1(v)} G_D(z,p)
is subharmonic on U after removable extension, where
 G_D(z,p)=log |(1-conj(p)*z)/(z-p)|
is the nonnegative Green function of the unit disk. The logarithmic singularities cancel at the marked points. Hence by the maximum principle u_0<=sqrt(3), u_1<=sqrt(12) on U.

Set R*=129/5000=0.0258. If z belongs to U and |z|>=R*, then |z-p|>=3/10000 and |1-conj(p)*z|<=1+r0. Thus the quotient in the Green function is <3420, its logarithm is <33/4, and the certificate proves
 H_0(f(z)) < 7/4 + 3*(33/4)/(157/50) < 10,
 H_1(f(z)) < 7/2 + 2*(33/4)/(157/50) < 10.
Therefore every preimage in U of the filled cusp neighborhood V_v(10) lies in |z|<R*. Here V_v(M) is the embedded target cusp at height >M, including the puncture v; in the cusp coordinate q it is the disk |q|<exp(-pi*M), with q(v)=0. Standard cusp neighborhoods are embedded for M>=1. These filled finite cusp disks are relatively compact in the value plane and omit the other label.

## 2. Merging points without losing the radius margin

Claim: every component of f^-1(V_v(13)) in U has degree one over that target disk.

Suppose a component has degree >=2. Both the V_v(13) and V_v(10) preimages are separated from gamma, because the target height there is <4. Each component of either preimage is relatively compact in U and the restriction of f to it is proper onto the respective filled cusp disk: boundary points map to the boundary, and any limiting point with image in the interior would belong to the same component. A proper nonconstant holomorphic map of a connected domain onto a disk with degree >=2 must have a critical point; otherwise it is an unbranched covering of a simply connected disk and has degree one.

Choose such a critical point d in the deep component. Let W be the component of f^-1(V_v(10)) in U containing it. In the normalized target coordinate zeta=exp(10*pi)*q, the value a=zeta(f(d)) satisfies |a|<exp(-3*pi)<1/10000.

Use a quasiconformal homeomorphism of the normalized disk
 Phi(zeta)=zeta-a*chi(|zeta|),
where chi=1 on [0,1/4], decreases linearly to zero at 1/2, and is zero thereafter. It extends to the plane as the identity outside |zeta|<=1/2. The perturbation has Lipschitz norm at most 4|a|<1/2500, so Phi is globally bi-Lipschitz (invert by contraction), orientation-preserving, and its maximal dilatation is at most
 K=(1+4|a|)/(1-4|a|)<1001/1000.
It fixes a neighborhood of the unit circle and sends a to 0.

Define a quasiregular map g on the full unit disk by replacing f on W with zeta^-1 composed with Phi composed with zeta composed with f, and leaving f unchanged elsewhere. This glues continuously and locally quasiregularly, because Phi is the identity in a neighborhood of the target boundary. The other label is unaffected. On W the total multiplicity of the v-fiber is unchanged by properness, and at least one of the new v-points has multiplicity >=2 (the critical point d); before surgery all points were simple. Thus the new marked set has at most four distinct points and total multiplicities remain 3 and 2. All new points in W have modulus <R*, by the localization above; unchanged points have modulus <=r0.

By Stoilow factorization / the measurable Riemann mapping theorem, write g=h composed with psi, where psi is a K-quasiconformal self-homeomorphism of the unit disk, normalized to fix 0, and h is holomorphic. For such psi the planar quasiconformal Schwarz lemma gives
 |psi(z)| <= Phi_K(|z|) <= 4^(1-1/K)*|z|^(1/K),
where Phi_K is the Hersch–Pfluger distortion function. At R* the right side is at most R* exp((1-1/K)*log(4/R*)).
The exact certificate checks log(4/R*)<6, exp(0.006)<1.007, and
 R* * 1.007 = 0.0259806 < 0.026.
Consequently h is admissible, with total multiplicity 5, at most four distinct marked points, and radius <0.026. This contradicts the preceding R3/R7 analytic exclusion of that profile.

This proves the claim under the previously stated analytic reductions. In particular any critical point of f within U lies outside both deep finite-cusp neighborhoods V_v(13); these preimages consist of conformal sheets, one for each simple marked point of the corresponding label. No new points may appear near the boundary of the original disk: outside W the quasiregular function is exactly f, and psi is a bijection of the entire disk.

## 3. Quantitative exclusion of every short same-label internal cuff

Let delta be an essential simple closed geodesic in the core whose bounded interior contains at least two marked points, all of the same label v. Suppose its length b<=3/10. Its image has nonzero winding count k>=2 around v, and zero around the other label. If the monodromy is hyperbolic, its length is at least 2 acosh(3), contradicting Schwarz–Pick. If parabolic, the image represents a conjugate of the k-th power of the v-cusp generator. At each point of delta its target displacement in this cusp coordinate is 2 asinh(k/y), where y is normalized height. It is at most b by Schwarz–Pick. Therefore
 y >= k/sinh(b/2) >= 2/sinh(3/20) > 13.
So f(delta) is contained in the filled target disk V_v(13). Since f is holomorphic on the bounded interior of delta and V_v(13) is simply connected, the argument principle for every value outside that target disk implies f maps the entire interior into V_v(13). (The winding of the boundary image about such a value is zero.) It follows that one component of the V_v(13) preimage contains both marked points and has degree >=2, contradicting section 2.

Thus every same-label internal cuff has length >3/10. Mixed-label cuffs have length >1/2 by R13 section 6. Every nonperipheral simple closed geodesic in the finite core is either the outer gamma or one of these two types. The result is a uniform lower bound for all essential internal cuffs, not a proof of G8 nonexistence.

## 4. An explicit compact geometry gate for a future certified search

Double the core along gamma. It is a complete finite-area hyperbolic surface of area 16*pi with ten cusps. Every essential simple geodesic of the double either is gamma, stays on one side, or crosses gamma. In the last case the collar theorem gives length at least twice the half-width w=asinh(1/sinh(ell/2)). The inequality sinh(3/20)*sinh(47/20)<1 proves 2w>3/10. Hence every essential simple geodesic of the double has length >3/10. Nonsimple primitive geodesics have length >=2 acosh(3) by Yamada, and powers do not reduce it. Therefore the systole of the double is >3/10, and the usual Mumford compactness theorem yields precompactness in moduli (not in arbitrary marked Teichmuller coordinates).

There is also a finite bounded-length generating-graph construction. Remove the open standard length-2 cusp neighborhoods from the original core, retaining their boundaries, to form a connected truncated core. At every point of this truncation the injectivity radius in the double is >3/20: hyperbolic deck transformations have translation length >3/10 and parabolic ones have displacement at least 2 asinh(1) outside the standard cusp neighborhoods. Choose a maximal eta-separated net of the truncation in the double metric, eta=1/30, containing a chosen basepoint on gamma. It has at most 57600 points by disjoint embedded balls of radius eta/2, each of area >=pi*(eta/2)^2, and area 16*pi of the double.

Connect vertices of distance <3eta by shortest geodesics in the double and fold them into the original core by the reflection across gamma (a continuous length-nonincreasing retraction). Every loop in the truncation is homotopic to a graph loop after folding: subdivide into arcs of length <eta and choose nearest net vertices. Each replacement quadrilateral lies within a ball of radius 3eta centered at a net vertex, smaller than the injectivity radius, and hence is contractible in the double. Fold the homotopy. The truncation is a deformation retract of the core. The graph is connected by the same approximation of paths. A spanning tree yields a generating set of loops in the core of length at most (2*57600-1)*3eta<11520.

Normalize the target outer word to W=A²BAB and then translate by a power of W so that the target lift of the basepoint projects to one fundamental segment of its axis. Section 3 of R13 places that lift within log sqrt(2) of the segment, a compact subset of H. Schwarz–Pick bounds the displacements of the target images of the graph generators by 11520. Proper discontinuity implies that only finitely many target group elements are possible for these bounded-length generator images after this normalization. This is an existence reduction with extremely loose bounds; it is not an implemented feasible enumeration of marked geometries.

The full G8 elimination would require rigorous optimization of the R13 integrated deficit over admissible geometry and monodromy, or a new inequality. Compactness alone, even with an explicit systole cutoff, does not guarantee contraction <=0.9755.

References: prior R13_R14_CUSPS.md, R7/R9; standard Stoilow factorization and planar measurable Riemann mapping theorem; Hersch–Pfluger planar distortion bound, e.g. D. Partyka, Approximation of the Hersch–Pfluger distortion function, Ann. Acad. Sci. Fenn. A.I. Math. 18 (1993), 343–354, proof of Lemma 1.2, p.345, https://www.acadsci.fi/mathematica/Vol18/partyka.pdf. Yamada's nonsimple length bound and the standard collar and Mumford compactness theorems. All external analytic statements and the proof itself still require independent review.

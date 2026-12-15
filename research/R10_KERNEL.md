# R10 — audit of the kernel criterion and paired-orbit refinement

R9's one-point criteria d<=0.8 (G1) or d<=2.8 (G8) are sufficient but vacuous. Do not treat them as plausible targets. The R9 modulus bound and numeric length windows are unaffected.

## Nontrivial kernel elements have nonsimple axes

On the punctured disk, any essential simple closed curve surrounds a nonempty collection of marked points; its image in the abelianization of pi_1(C minus {0,1}) has a nonzero component, by positive local multiplicities. Powers of such curves also have nonzero abelianization. In particular no nonidentity element of the kernel is peripheral or a power of a simple curve. Its hyperbolic translation length lambda is at least 2 acosh(3) by Yamada's universal lower bound for nonsimple closed geodesics (apply to the primitive root if necessary). Hence every displacement is at least 2 acosh(3)>3.525. Reference: Basmajian, Universal length bounds for non-simple closed geodesics on hyperbolic surfaces, J. Topol. 6 (2013), doi:10.1112/jtopol/jtt005; Basmajian, Parlier, Vo, arXiv:2210.12966, discussion of Yamada's theorem.

## Multiple orbit zeros

Normalize the universal-cover lift at z and its value. Each distinct nonidentity kernel element k_i yields a distinct extra zero b_i, with |b_i|=tanh(d(z,k_i z)/2). Dividing a bounded holomorphic disk map by the finite Blaschke product with these zeros and its zero at 0 preserves the bound 1 (maximum principle on circles tending to the unit circle). Therefore ||df|| <= product_i |b_i|. In particular k and k^{-1} are distinct and have equal displacement, so ||df|| <= tanh(d(z,kz)/2)^2.

## A sharper one-point sufficient condition for G8

Let d(z0,k z0)<=3.8 at one point of the outer geodesic. Write R0 for the distance from z0 to the axis of k. The standard hyperbolic displacement identity is sinh(d(z,kz)/2)=sinh(lambda/2)*cosh(dist(z,axis(k))). Set p0=sinh(lambda/2)*cosh R0 and b0=sinh(lambda/2)*sinh R0. Then p0<=sinh(1.9)<p=3.26817, and b0^2=p0^2-sinh^2(lambda/2)<=p^2-8<b^2, b=1.63736.

At arc length s from x0 in either direction around the outer geodesic, the lifted point has axis distance <=R0+s. Thus sinh(d/2)<=S(s)=p*cosh(s)+b*sinh(s). The paired-orbit derivative bound gives ||df||<=S(s)^2/(1+S(s)^2).

If ell<=4.7, integrate on both arcs of length ell/2, and use positivity to extend to 4.7/2. The exact right Darboux sum in check_kernel.py proves
  2*integral_0^(4.7/2) S(s)^2/(1+S(s)^2) ds < 4.584863339 < 2 acosh(5).
This contradicts the trace lower bound for the length of f(gamma). Therefore ell>4.7; by R9 this would exclude G8 below the candidate value mu. This threshold is above the universal nonsimple lower bound, unlike the R9 one-point criterion. No claim is made that every G8 configuration satisfies it.

Other sufficient conditions, certified numerically with exact fractions: if a nontrivial kernel displacement <=5 is available at every point of gamma in G8, the paired-orbit estimate contradicts ell<=4.7. For G1, four distinct nontrivial orbit elements with displacement <=15/4 at every point would contradict ell<=4.25. These uniform geometric assertions are not proved and could be false; they are tests for a possible route, not assumptions to hide in a final theorem.

## Status

The analytic arguments in R9/R10 need human review and full formalization. Both G1 and G8 remain unresolved. The primary next objective is a uniform integrated derivative deficit or a genuinely different geometric deformation argument. The proposed global bound remains 0.009885. No publication or priority claim.

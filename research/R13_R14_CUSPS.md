# R13–R14 — Clark-measure contraction and quantitative geometric exclusion criteria for G8

Status: analytic proof draft; exact numerical certificates executed independently in Python. The new elementary Lean lemmas formalize arithmetic and finite weighted variance, not the analytic surface theory. R14 remains open: no uniform contraction at the required value has been proved. Throughout the G8 exclusion arguments, the earlier R9 length window and the small-radius monodromy classification are explicit analytic inputs. No claim of novelty or independent review.

## 1. Setting

Let X be the disk punctured at the five simple marked points of a G8 function, and Y=C minus {0,1}. Use curvature -1. Suppose a strict improvement of the two-point extremal value is possible. By the preceding R9/R5 reductions, the outer geodesic gamma of X has length ell<T=4.7, and its target word is conjugate to W=A²BAB (after labeling the three zeros A and two 1-points B). In the standard Gamma(2) representation,
 A=[1,2;0,1], B=[1,0;-2,1], W=[13,-10;4,-3].
The target translation length is L=2 acosh(5). It is enough to prove the length of f(gamma) is strictly below L. In particular a uniform hyperbolic derivative bound theta<=1951/2000=0.9755 suffices, as the exact certificate verifies theta*T<L.

## 2. Clark-measure deficit for repeated cusp lifts

This argument works for any holomorphic map of punctured surfaces with the local degree-one hypotheses below. Let F be the equivariant map of universal disks. Center the source at a lift x and the target at y=F(x), obtaining g:D->D with g(0)=0. For a target ideal point eta, the positive harmonic function Re[(eta+g)/(eta-g)] has a Herglotz representation by a probability measure sigma_eta on the unit circle (Aleksandrov–Clark measure). Expansion at zero gives
 g'(0)/eta = integral conjugate(xi) d sigma_eta(xi).
Thus
 1-|g'(0)|² = (1/2) integral integral |xi-zeta|² d sigma_eta(xi) d sigma_eta(zeta).
In particular, two different atoms of masses m_i,m_j imply the lower bound m_i*m_j*|xi_i-xi_j|² for this deficit.

For a cusp lift xi of the source mapping to eta, let B_xi(x) denote its normalized horoball height, using the embedded cusp neighborhood of horocycle length 2: in a half-plane coordinate where its parabolic generator is z->z+2h, height is Im(z)/h. Use the same convention in the target. For a simple marked point, local holomorphic coordinates on the two cusps are exp(pi*i*z/h_source) and exp(pi*i*w/h_target). Since the original function has local degree 1, an analytic logarithm of the local power-series relation gives
 w/h_target = z/h_source + constant + O(exp(-pi*Im(z)/h_source))
as Im(z) tends to infinity. Therefore the atom at xi in sigma_eta has mass B_xi(x)/B_eta(y). Indeed, divide the positive harmonic function above by the Poisson kernel at xi and take the radial limit; the bounded error in the expansion disappears and the limit gives precisely the atom mass. This is also the usual reciprocal angular derivative formula for Clark atoms.

Suppose two distinct source cusp lifts xi_i,xi_j map to the SAME target cusp lift eta. Let D be the distance between their disjoint standard closed horoballs, and R the distance from x to the ideal geodesic joining xi_i to xi_j. In half-plane coordinates taking the two ideal points to infinity and zero, their horoballs are Im(z)>=h_i and Im(-1/z)>=h_j. Hence D=log(h_i*h_j), cosh R=|z|/Im(z),
 B_i(x)*B_j(x)=exp(-D)*sech² R,
 |xi_i-xi_j|²=4 sech² R
in the centered disk. The variance inequality yields the exact structural bound

 1-||df(x)||_hyp² >= 4 exp(-D) sech⁴(R) / B_eta(y)².     (13.1)

More generally sum the pairwise contributions for any finite collection of distinct source cusp lifts having the same image cusp lift. This does not require the function to have any real symmetry.

Existence of some repeated-image pair follows from surjectivity of f_* (R5/R11): two source cusps of the same label have target fixed points in the same target deck-group orbit, and a source deck transformation lifting the required target conjugation aligns the fixed points. Distinct source punctures remain distinct cusp lifts. However this existence alone gives no usable upper bound on D or R.

## 3. Uniform control of the target height along the outer geodesic

Let y=F(x) for x on the lifted outer axis, and let W denote its target monodromy. Schwarz–Pick gives d(y,Wy)<=ell<T. The displacement identity
 sinh(d(y,Wy)/2)=sinh(L/2)*cosh(dist(y,axis(W)))
and the exact inequality sinh(2.35)^2<27 imply
 cosh(dist(y,axis(W)))<sqrt(27/24)=cosh(log sqrt(2)).
Thus y is less than log sqrt(2) from the target axis.

In the coordinate of an A-type target cusp (a conjugate of infinity under Gamma(2)), horocycle length 2 corresponds to height Im(z)=1. Conjugate W by the same integral matrix. Since Gamma(2) is abelian modulo 4, the lower-left entry c of the conjugate is divisible by 4, from W modulo 4. It is nonzero (the hyperbolic fixed points are irrational). The Euclidean radius and maximum height of its semicircular axis is sqrt(tr(W)^2-4)/(2|c|)<=sqrt(96)/8=sqrt(3/2). Log height is 1-Lipschitz in the hyperbolic metric, so B_eta(y)^2<3.

For a B-type target cusp use the integral conjugation taking 0 to infinity, given by S=[0,-1;1,0], and then Gamma(2) conjugation. The lower-left entry is nonzero and even, so the corresponding bound is B_eta(y)^2<12. The same bound 12 applies to the third cusp type, represented by rational 1 in the modular coordinate, using G=[1,0;1,1]. Conjugation by an integer determinant-one matrix preserves Gamma(2). These are upper bounds for every lift of each cusp, not just a chosen representative.

Combining with (13.1) gives a geometric test without the unknown target value:
 1-||df(x)||_hyp² >= 4 exp(-D)/(C cosh⁴ R), with C=3 for A, C=12 for B.  (13.2)

## 4. Exact sufficient conditions for R13 and R14

The script check_cusps.py proves, using rational Taylor enclosures for exp and cosh, the following pointwise sufficient conditions at x on gamma:
- an A-pair as above with D<=2 and R<=4/5 yields deficit greater than 0.05639;
- a B-pair with D<=1 and R<=3/5 yields deficit greater than 0.06209.
Both exceed 1-(1951/2000)^2=0.04839975. If either condition holds at every point of gamma (pairs may vary), the desired uniform contraction follows and this G8 configuration is excluded.

One need not prove a uniform pointwise inequality. A single A-pair with D<=1 and R<=1/2 at any point x0 of gamma suffices to exclude G8. So does D<=3/2, R<=1/4. Indeed the distance to the chosen ideal geodesic increases by at most s along either arc from x0. Use sqrt(1-u)<=1-u/2 and integrate, with T=4.7:
 length(f(gamma)) <= T - (4 exp(-Dmax)/3)*[J(tanh(Rmax+T/2))-J(tanh Rmax)],
 where J(u)=u-u^3/3, since integral sech^4(s) ds=J(tanh s). To extend from ell to T, the integrand 1-(2 exp(-Dmax)/3)*sech^4(Rmax+s) is nonnegative. The certified upper bounds are respectively less than 4.583554 and 4.573106, both below L>4.584863339.

The missing step is a universal geometric existence statement for such a pair, or an integrated sum of the contributions in (13.1) sufficiently large for every potential G8 function. This is not implied by the monodromy word alone.

## 5. Stronger one-point kernel criterion (independent of Clark measures)

R10 used the triangle inequality for distance from the outer geodesic to the axis of a kernel element k. A sharper argument exploits both directions along gamma simultaneously. Let lambda be the translation length of k, and S=sinh(lambda/2). By the nonsimple-geodesic lower bound used in R10, S²>=8. Assume d(x0,kx0)<=81/20=4.05 and put P=sinh(81/40)^2.

Parametrize the lifted outer axis by signed arc length s from x0. In the hyperboloid model, the signed distance r(s) to the axis of k satisfies sinh r(s)=u cosh s+v sinh s with |v|<=cosh r(0), u=sinh r(0). This follows by taking the Minkowski inner product with the fixed unit normal to the axis and using the geodesic formula. Write Q(s)=sinh²(d(x(s),kx(s))/2)=S²*(1+sinh² r(s)). Then
 (Q(s)+Q(-s))/2 <= P+(2P-8)*sinh² s,
using cancellation of the cross terms, Q(0)<=P, and S²>=8.
The paired-orbit Schwarz bound of R10 is Q/(1+Q). Since this function is increasing and concave on nonnegative Q, averaging and integrating give
 length(f(gamma)) <= T - 2*integral_0^(T/2) ds/[1+P+(2P-8)*sinh² s].
Here the integrand for the upper length estimate is nonnegative, so extending to T is valid. The exact right sum for the decreasing deficit integrand, with 1024 intervals, proves this bound is less than 4.579669 < L. Hence a kernel displacement <=4.05 at one point of gamma suffices. This improves the R10 threshold 3.8, but the existence of such an element is still not established.

## 6. A uniform lower bound for mixed-label internal cuffs

This result constrains the geometry of every remaining G8 configuration, not just one satisfying the preceding sufficient tests.

Let H_infty on Y be the supremum of all normalized horoball heights associated with lifts of the third cusp (the puncture infinity in the original value plane). This is a well-defined deck-invariant continuous subharmonic function: in any modular half-plane coordinate its component functions are positive harmonic functions of the form Im(z)/|cz+d|², with integral primitive rows (c,d). On compact subsets, the functions tend uniformly to zero as |c|+|d| tends to infinity, hence the supremum is locally a finite maximum. Near either finite value cusp, use its normalized half-plane coordinate with Im(z)->infinity. All rows associated with the third cusp have c nonzero in this coordinate, giving the uniform bound 1/Im(z). Thus H_infty extends continuously by zero at the finite punctures, and is subharmonic across them (removable singularities for bounded-above subharmonic functions).

It follows that H_infty composed with the holomorphic f is subharmonic on the filled interior of gamma, including all marked points. The maximum principle and section 3 give H_infty(f(z))<=sqrt(12) throughout that interior.

Let delta be an essential simple closed geodesic inside the outer core surrounding at least one point of each label. The image has nonzero positive winding counts about both finite punctures by the argument principle. If the monodromy is hyperbolic, its length is at least 2 acosh(3) by the minimum nonperipheral length theorem of Bergweiler–Eremenko. If it is parabolic, it must belong to the third cusp and be conjugate to its k-th power (k>=1), because the two finite cusp parabolics have only one nonzero winding component. In the coordinate of that third cusp, its generator translates by 2, and the height of every relevant lift of f(z) is at most sqrt(12). For a basepoint on delta the displacement of the target parabolic power is 2 asinh(k/y), hence Schwarz–Pick gives
 length(delta)>=2 asinh(k/sqrt(12)).
In particular every such mixed-label cuff has length >1/2, and a cuff with parabolic exponent k>=2 has length >1. The certificate checks these last comparisons by squaring the corresponding sinh values. This rules out degenerations of mixed-label cuffs under the R9 length window. Same-label cuffs are not covered by this argument; their quantitative exclusion is still needed.

## 7. R14 and next research gate

The results give several distinct sufficient exclusion tests and an unconditional-within-the-prior-analytic-reductions lower bound on mixed-label cuffs. They do NOT prove that every admissible G8 configuration satisfies an exclusion test. In particular a bound on the outer geodesic length and the word A²BAB does not supply the required bounds on distances of aligned cusp lifts or on all kernel displacements.

A productive next route is quantitative control of the same-label cuffs using the previous collision exclusion and holomorphic deformation (or a new explicit estimate), followed by an interval-certified search over Fenchel–Nielsen parameters with fixed topology and the target word. The geometric constraints and admissible monodromy markings must themselves be certified; simply enumerating a finite collection of arbitrary surfaces is insufficient. Alternatively seek a lower bound for the integrated full Clark variance over gamma. Only then can R14 be called complete. G1 is still open too.

References:
- Bergweiler–Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), arXiv:1111.2296, trace estimates and Corollary 5.2.
- Classical Herglotz representation and Aleksandrov–Clark atom formula; see Analytic mappings of the unit disk which almost preserve hyperbolic area, Proc. Lond. Math. Soc., doi:10.1112/plms.70001, section 6.
- R9/R10 for geometric modulus estimates and the kernel bounds; analytic proofs are not independently reviewed.

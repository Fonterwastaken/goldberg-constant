# R11 — structural variational lemma and compactness for G1 and G8

Status: mathematical proof draft, not independently reviewed. The exact conjecture A2=mu remains unresolved. The results here do not assert novelty and do not depend on the R9/R10 numerical criteria except where explicitly indicated.

## 1. Boundary escape and active support

Let f:D->C be holomorphic, with finitely many nonempty, disjoint fibers P0=f^-1(0), P1=f^-1(1), all points simple. Assume f minimizes r=max{|p|:p in P0 union P1} over functions with the same two cardinalities (a local minimum under the deformations below suffices). In particular 0<r<1.

Call a label v in {0,1} escaping if there is a sequence z_j tending in modulus to 1 such that f(z_j)->v. Equivalently v is not escaping precisely when there are R<1 and delta>0 with |f(z)-v|>=delta for R<|z|<1. Let S be the set of active points (|p|=r) whose labels are escaping.

**Theorem.** 0 belongs to the Euclidean convex hull of S. In particular S is nonempty. Neither the finite-core area bound nor any assumption of symmetry is used.

Proof. First consider both labels nonescaping. Increase R to contain all marks strictly. Choose a polynomial H satisfying H(p)=p f'(p) at each marked point, by finite polynomial interpolation. For small real t>0 put f_t=f+tH. The polynomial is bounded on D. On the outer annulus the uniform margins for both values prevent new preimages. Rouché on |z|=R preserves both total counts; the implicit function theorem gives a unique simple continuation p(t) with p'(0)=-p. Every active point therefore moves strictly inward, and the inactive points stay within radius r by continuity. This contradicts minimality.

If both labels escape, suppose 0 is not in conv S. Finite-dimensional strict separation gives u with Re(p conjugate(u))>0 for all active p. Put T_t(z)=(z-tu)/(1-t conjugate(u)z). For |p|=r the derivative at 0 of |T_t(p)|² is -2(1-r²)Re(p conjugate(u))<0. Precomposing f by T_t^-1 decreases r, contradiction.

It remains to consider exactly one escaping label w and one nonescaping label v. If S is nonempty but 0 is not in conv S, choose u as above for S; if S is empty set u=0. For a polynomial H put
 f_t(z)=f(z)+t(f(z)-w)H(z).
This preserves the w-fiber and its simple multiplicities exactly on D as long as |t| sup_D |H|<1, since f_t-w=(f-w)(1+tH). For the nonescaping v, choose R and delta as above. In the annulus |z|>R,
 |f_t-f|/|f-v| <= |t| sup|H| (1+1/delta).
For sufficiently small t this ratio is less than 1. Thus no new v-points arise there; Rouché on |z|=R preserves the total number, and the implicit function theorem keeps them simple. At any p in Pv the derivative is
 p'(0)=-(v-w)H(p)/f'(p).
By interpolation these derivatives can be assigned arbitrarily and simultaneously. Choose p'(0)=u-conjugate(u)p²-p at every active v-point (arbitrary, e.g. zero, at inactive v-points). Then the derivative of T_t(p(t)) at zero is -p. For active w-points the strict separation choice of u gives inward motion. For active v-points the assigned velocity gives inward motion. Inactive points remain inactive for small t. The admissible function f_t composed with T_t^-1 therefore has smaller r, contradiction. This proves the theorem.

The theorem only uses simple points; it must not be applied to multiple zeros without additional work.

## 2. Consequences for G1

Write a for the singleton 0-point, b,c for the two 1-points, after swapping labels if necessary.

(i) Label 1 must be escaping. Otherwise S is empty or consists solely of a single nonzero active point, whose convex hull cannot contain 0.

(ii) If label 0 is nonescaping, then S consists of both b,c, and b=-c, |b|=|c|=r. Indeed two distinct vectors of equal positive norm contain 0 in their segment exactly when they are antipodal. The point a can be anywhere in the closed disk of radius r consistent with distinctness. It has not been proved that a=0, that the function is real, or that this case is impossible. The Belgian Chocolate result cannot automatically be applied.

(iii) If both labels escape, the active support is either two antipodal points (of either label combination) or all three points on the radius-r circle with 0 in their convex hull.

Thus every genuine G1 minimizer must either have an escaping repeated label and a special antipodal geometry (singleton nonescaping), or both labels escaping with the stated active-support constraint.

## 3. Consequences for G8

For three simple zeros and two simple 1-points at least one of the labels escapes. If only label 1 escapes, both 1-points are active and antipodal. If only label 0 escapes, its active support consists of an antipodal pair or three active zeros whose convex hull contains 0. If both escape, planar Caratheodory gives an active support of at most three points.

These are restrictions on global minimizers, not on all admissible configurations. They do not prove G8 impossible. Boundary escape itself is compatible with a holomorphic map having finitely many exact 0- and 1-points.

## 4. Compactness with multiplicity preservation

Fix positive distinct total multiplicities m,n and a cutoff R0<1. For a sequence of admissible functions f_j with all marked points in |z|<=R0, Montel's theorem on R0<|z|<1 yields a subsequence converging spherically to a meromorphic function or a constant. No constant is possible: on a circle |z|=R>R0 the winding numbers of f_j and f_j-1 are m,n. A finite constant different from 0,1 forces both indices to vanish; a constant 0 or 1 forces one index to vanish. Convergence to infinity forces |f_j|>1 on the circle, so Rouché gives m=n. All contradict the assumptions.

The nonconstant meromorphic limit has no poles on the annulus: a small closed circle around an isolated pole would give uniform boundedness of f_j on that circle and hence inside by the maximum modulus principle. Thus convergence is ordinary locally uniform on the annulus. On any circle there, uniform convergence and the maximum principle for differences extend the convergence to its interior. These interiors exhaust D. The limiting function f is holomorphic and nonconstant on D, omits 0 and 1 on the outer annulus by Hurwitz, and has the same total multiplicities by Rouché on circles in the annulus.

Consequently any minimizing sequence in a fixed simple profile has an extremal limit in its collision closure. Marked points of opposite label cannot collide (uniform convergence); the only possible profile changes are merging points of the same label.

For G1, let alpha be its infimum. The two-point extremal h of Bergweiler–Eremenko (2013, Theorems 1.4–1.5) gives alpha<=mu: first use h(s z) with s<1 tending to 1 and s>mu, so the two marked points remain inside and the function extends past the closed disk. Perturb by a sufficiently small generic constant. Rouché preserves both total multiplicities, and the double point splits into two simple points (avoid the finitely many nearby critical values); the other point remains simple. The resulting radii tend to mu by choosing s->1 and the perturbations->0.

If alpha<mu, the compactness argument yields a minimizer in G1 itself, since a collision would put it in the two-point class and hence give radius >=mu by definition. Thus to prove alpha=mu it suffices to rule out the minimizers classified in section 2. More quantitatively, at any fixed cutoff r0<mu all nonempty G1 families have uniform positive pairwise separation, by compactness.

For G8 at cutoff r0<=0.0255, the same statement holds **conditional on the earlier R3/R7 geometric elimination of q<=4 at total multiplicity five and the exact cutoff mu<0.0255 where used**: collisions enter the excluded profile. If any G8 counterexample exists, there is then a minimizing one obeying section 3.

## 5. Strict, uniform Schwarz–Pick deficit on compact regions

For a compact family of configurations with marks uniformly separated, and points x in a fixed compact subset of D uniformly separated from the marks, the hyperbolic derivatives ||df(x)|| are continuous in locally uniform convergence of f and convergence of the marked configurations. To see the needed metric continuity, characterize the reciprocal of the Poincare density (up to a fixed normalization) by the maximum derivative at 0 of holomorphic maps from D to the marked domain sending 0 to x; universal covers attain this maximum. The centered universal covers in varying marked disks form a normal family. Derivatives are bounded below by the derivative of an affine disk contained uniformly around x. A subsequential nonconstant limit avoids the limiting punctures by Hurwitz and gives the limsup inequality for the maximum derivative. For the reverse inequality restrict the limiting universal cover to a smaller concentric disk, translate by x_j-x, and note the compact image avoids the varying punctures and the outer boundary; then let the restriction radius tend to 1. This proves continuity. The target density is continuous on C minus {0,1}.

For small-radius G1/G8, the positive outer word classification (Bergweiler–Eremenko, Corollary 5.2, with the strict small-radius estimates as in R2/R5) and the elementary positive-word Schreier-graph argument imply surjectivity of f_* onto the rank-two free group. Indeed after a simultaneous conjugation the positive outer word is a product of positive conjugates of A or B in the subgroup H. In the Schreier graph of H, each factor has an edge chain consisting of one positive loop: the approach and return cancel. The positive product has a reduced path containing no negatively oriented edges, hence its edge chain can only contain loops. The path never leaves the base vertex and includes both labels, so H is the full group. This rules out injectivity for ranks 3 and 5, hence rules out equality in Schwarz–Pick at any point, because equality at one point would make the lifted disk map an automorphism and f a covering with injective f_*.

Compactness therefore yields a constant theta<1 bounding ||df|| uniformly on the above compact regions for these families, when the word and collision exclusions hold throughout the family. This is a qualitative statement, with no numerical estimate on theta. In particular, if a compact region contains the outer geodesics of such a family, the sufficient uniform thresholds from R9 are theta<2 acosh(5)/4.7 for G8 (approximately 0.9755), and theta<2 acosh(3)/4.25 for G1 (approximately 0.8295). Neither threshold has been established. A bare uniform strict contraction is insufficient to close either case.

## 5a. The compact region does contain all outer geodesics under a length cutoff

Here is a quantitative geometric compactness supplement to section 5. Suppose the marked points have modulus <=R0<1, pairwise Euclidean separation >=delta>0, and the outer simple geodesic gamma has hyperbolic length ell<=T. Then every p on gamma satisfies

 |p| <= R1 := tanh(atanh(R0)+T/4) < 1,
 |p-a| >= (1-R0*R1)*(delta/2)^(exp(T/2)) > 0

for every marked point a. Indeed the shorter arc of gamma between p and any q on gamma has length <=T/2. Since the hyperbolic metric of D is no larger than that of the punctured disk, gamma lies in the closed hyperbolic disk of D about p of radius T/2. Such a disk is also a Euclidean disk, hence contains the bounded interior of the Jordan curve gamma and all marks. The triangle inequality in D gives the first bound.

For the second, select another mark b with |b-a|>=delta. Since b is inside gamma, the maximum of |z-a| on the closed Jordan interior occurs on gamma, giving q on gamma with |q-a|>=delta. Apply T_a(z)=(z-a)/(1-conj(a)z). Then |T_a(q)|>=delta/2, and the domain D minus all marks embeds in D minus {a}. The punctured disk metric of curvature -1 after T_a is |dw|/(|w| log(1/|w|)). The radial distance lower bound and the shorter gamma arc imply
 |log(log(1/|T_a(p)|)/log(1/|T_a(q)|))| <= T/2.
Hence log(1/|T_a(p)|) <= exp(T/2)*log(2/delta) and |T_a(p)| >= (delta/2)^exp(T/2). Multiply by |1-conj(a)p| >=1-R0*R1.

Thus the continuity/compactness argument of section 5 really gives uniform strict contraction on all outer geodesics with bounded ell, not just on a chosen auxiliary compact region. For G8 the earlier collision and word reductions are still analytic inputs; for G1 use any fixed gap cutoff r0<mu so no collision is possible. The resulting theta<1 is nonconstructive, and may be too close to 1 to meet the numerical thresholds. This does not close either residual case.

## 6. Next mathematical target

G8: prove an explicit theta bound on the outer geodesics, or exploit the active-support constraints and boundary escape to prove impossibility of a minimum. G1: treat the antipodal repeated-label case with arbitrary singleton position and no real symmetry, and the both-escaping case. None is automatically covered by Belgian Chocolate. The variational lemma is elementary; its novelty and relation to existing extremal deformation theory require review.

References: Bergweiler–Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), arXiv:1111.2296, Theorems 1.4–1.5 and Corollary 5.2. Classical Montel, Hurwitz, Rouché and Schwarz–Pick theorems. See R9/R10 for conditional quantitative cutoffs.

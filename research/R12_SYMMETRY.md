# R12 — secondary minimizers and an exact exclusion of the real-symmetric G1 subclass

Status: mathematical draft, independently unreviewed. G1 and G8 are not fully eliminated. The symmetric exclusion uses the disk threshold theorem of Ji–Wang–Yu (arXiv:2611.38786v1, Theorem 2.1, 28 November 2026) as an external analytic input, not a theorem re-proved in Lean.

## 1. Secondary minimizers

Assume a minimum radius r is attained within a fixed all-simple profile and that the family of minimizers is compact with no collisions (as proved for G1 if its infimum is strictly less than mu, and conditionally for G8 using R3/R7). Among all minimum-radius functions choose one minimizing

 S = sum over all marked points p of |p|^2.

This minimum exists by compactness, since marked points converge as multisets without collisions.

For this chosen function, every marked point of a nonescaping label must be at the origin. Proof: if v is a nonescaping label and w the other label, use the multiplicative deformation f_t=f+t(f-w)H with polynomial H as in R11. Keep all w-points exactly fixed and assign p'(0)=-p simultaneously at all simple v-points. At a v-point initially at 0 choose H(0)=0, so that point is fixed exactly. Every nonzero v-point moves strictly inward, and no new points arise by the outer-annulus margin and Rouché. Thus the radius does not increase for small positive t, while S strictly decreases if there was a nonzero v-point. This contradicts the secondary minimality. No automorphism or symmetry assumption is needed.

Consequences:
- G8: if a strict counterexample exists, there is a minimizing counterexample for which BOTH labels escape, because both fibers contain at least two distinct points. This does not exclude both-escaping maps.
- G1: if alpha<mu, there is a minimizing counterexample for which either both labels escape, or the singleton label is nonescaping, its point is 0, and the two other points are antipodal on the radius-r circle (R11). By rotation they can be written it,-it. The latter geometric normalization does not imply real symmetry of f.

## 2. Exact numerical exclusion of the real-symmetric subclass

Let f:D->C be real-symmetric, with one simple zero at 0 and exactly two simple 1-points at it,-it. We prove t > 471/16000 = 0.0294375 > 0.0255 > mu, using the external Belgian Chocolate threshold theorem. Thus this subclass cannot improve the Goldberg two-point infimum.

The cited threshold theorem says t>=tan(pi d*/4), with d* the harmonic measure of the lower unit semicircle L at 0 in a balanced slit domain D_alpha. The domain G has lower boundary L and upper radial boundary exp(-sqrt(theta(pi-theta))+i theta), 0<=theta<=pi. Remove the real segment [-1,alpha], -1<alpha<0. At balance the harmonic measures of the curved upper boundary C and the two slit banks are equal. Denote the latter by b*. Then b*=(1-d*)/2 <=1/2.

Put R=1/5. The domain G contains |z|<R since exp(-pi/2)>1/5 (verified with a rational exponential upper bound below). Write epsilon=-alpha*. If epsilon>=R, we already have epsilon>=R/6. Otherwise consider the disk of radius R with slit [-R,-epsilon]. Put x=epsilon/R. The normalized disk automorphism A_x(zeta)=(zeta+x)/(1+x*zeta) sends the slit to [-1,0]; the principal square root sends the slit disk to the right half unit disk and 0 to sqrt(x). The map J(w)=w-1/w sends that half disk conformally to the left half-plane, with semicircle mapping to the interval [-2i,2i]. The harmonic measure at sqrt(x) of the semicircle is
 p(x)= (2/pi)*arctan(2 sqrt(x)/(1-x)) = (4/pi)*arctan(sqrt(x)).
By the maximum principle, 1-b* <= p(x): restrict the harmonic measure of the exterior boundary of D_alpha to the small slit disk, where it is zero on the slit and at most one on the circle. Hence p(x)>=1/2, so x>=tan^2(pi/8)=3-2 sqrt(2)>1/6. The latter strict comparison follows by squaring sqrt(2)<17/12. Thus D_alpha contains the smaller slit disk U of radius R with slit [-R,-R/6], regardless of epsilon.

Let H_- be the harmonic measure of L in the lower unit half disk, which is contained in D_alpha. It is
 H_-(z)=(2/pi)*arctan(2|Im z|/(1-|z|^2))
for Im z<0, by the Cayley map to a quadrant. The harmonic measure H_L in D_alpha dominates H_- there (compare boundary values). Restrict H_L to U. On the lower circular arc of U it is at least H_-, and elsewhere its boundary values are nonnegative. By harmonic measure comparison,
 d* >= integral over the lower circular arc of U of H_-(z) d omega_U(0,z).
Exceptional corner points do not affect harmonic measure.

## 3. Exact lower integral

Now fix x=1/6, R=1/5 and s=(1-x)/sqrt(x)=5/sqrt(6). Under the explicit conformal map of U to the left half-plane, the lower small circular arc is parametrized by J(w)=-i t, 0<=t<=2, where w is on the lower unit semicircle of the right half disk. The Poisson density is s/(pi*(s^2+t^2)). If z=R*(w^2-x)/(1-x*w^2), direct calculation gives
 |Im z|/R = (1-x^2)*t*sqrt(1-t^2/4)/((1-x)^2+x*t^2).

Set A=2R/(1-R^2)=5/12. Since arctan u >= u-u^3/3 >= u*(1-A^2/3) for 0<=u<=A, and pi<22/7, s>2, the integrand in the preceding lower bound for d* is at least

 C*t*sqrt(1-t^2/4) / [((1-x)^2+x*t^2)*(s^2+t^2)],
 C=2*(7/22)^2*(1-A^2/3)*A*(1-x^2)*2.

For 0<=v<=1, sqrt(1-v)>=(1-v)*(1+v/2), as is seen by squaring. Divide [0,2] into 1024 equal intervals [l,h]. Use t>=l, the decreasing polynomial lower bound at v=h^2/4, and the increasing denominator at h to give a rational lower rectangle. Round each contribution downward to a multiple of 10^-14. The exact sum is
 1875141828151/50000000000000 = 0.03750283656302 > 3/80.
Thus d*>3/80. Since pi>157/50 and tan u>=u for u in [0,pi/2),
 t >= tan(pi*d*/4) > (157/50)*(3/80)/4 = 471/16000 > 51/2000.

This is a rigorous rational numerical implication of the cited analytic threshold theorem and the harmonic comparison. No numerical approximation to delta* or t* is needed. The checker uses only Python fractions. It does not formalize the complex analysis or the external theorem.

## 4. Remaining G1 gap

The previous secondary minimization reduces a hypothetical G1 counterexample to two types:
 (A) both labels escape;
 (B) only the repeated label escapes, singleton at 0, repeated points at ±it.
The real-symmetric subset of (B) is now excluded. An arbitrary complex-valued holomorphic map with these marked fibers need not be real-symmetric. A general symmetry reduction or a harmonic comparison without real symmetry is still missing, as is type (A). For G8, both-escaping minimizers remain open. No full solution or priority claim.

References:
- W. Bergweiler, A. Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), arXiv:1111.2296.
- X. Ji, L. Wang, W. Yu, The Exact Stabilizability Threshold for the Belgian Chocolate Problem, arXiv:2611.38786v1, Theorem 2.1 and Section 3 (2026).
- R11: structural perturbation theorem and compactness.

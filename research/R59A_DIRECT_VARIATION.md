# R59A — direct first-order Beltrami realization, without a smooth flow

Status: classical proof candidate, independently of the unverified sample certifiers. This is a simplification of R17 §5 and R48, not independent review or a new unconditional Lean theorem. The use of standard principal-solution theory and Stoilow factorization is explicit. No claim that the global conjecture is solved.

## Statement (local realization)

Let f be holomorphic on the open unit disk D, with finite marked sets f^{-1}(0) and f^{-1}(1), positive unequal total multiplicities, and d in D a critical point outside both marked sets. Fix c in C and a disk automorphism generator W0(z)=a0-conj(a0) z^2+i b0 z. There is a family of holomorphic admissible functions f_t for small real t, with exactly the same marked multiplicities, whose corresponding marked positions satisfy

p_t=p+t[-c/(p-d)+conj(c)*p^3/(1-p conj(d))+W0(p)]+O(t^2).

The remainder is for the fixed function, point and choices, not uniform over all possible configurations. This is all that first-order optimality requires. No assertion about f extending to the boundary is needed.

## 1. Supported perturbation and actual Beltrami coefficient

Choose a small disk about d containing no marks and no other critical points in its closure. If d != 0 choose it disjoint from zero. Let chi be a smooth real cutoff supported in that disk, one in a smaller disk about d. Its derivative support is compact and avoids d, all other critical points, the marks, zero and the circle; this also works if d=0, as the derivative support is an annulus.

Set P(z)=c/(z-d), and g_t=f+t chi f'P. The product f'P has removable singularity at d, so g_t is smooth throughout D and holomorphic wherever chi is locally constant. On the compact support of chi, both |f| and |f-1| have positive minima. For sufficiently small |t| the perturbation there is smaller than both minima. Off that compact set g_t=f. Thus g_t has exactly the original marked fibers and agrees with f on neighborhoods of every mark.

On the support of partial_bar chi, f' has positive minimum modulus and the complex derivative of the perturbation is bounded. On a fixed neighborhood of this support,
g_{t,bar z}=t f' partial_bar(chi P),
g_{t,z}=f'[1+t B0],
where B0=(f''/f')chi P+partial(chi P) is bounded there. Hence g_t is quasiregular for small |t| and its Beltrami coefficient satisfies
mu_t=t A+O(t^2) in L-infinity and in each finite L^p,
A=partial_bar(chi P)=(partial_bar chi)P on the transition and zero elsewhere.
Indeed the quotient differs from t A by -t^2 A B0/(1+t B0) there, and both are zero outside. Set the coefficient zero at isolated critical points in the holomorphic region. There is no need to divide by f' near d or near any other critical point. The coefficient is supported on one fixed compact subset of D bounded away from 0 and S^1.

## 2. First-order estimate for the actual principal solution

Write J(z)=1/conj z. Extend mu_t to the plane by reflection:
nu_t(z)=mu_t(z) in D and
nu_t(z)=(z/conj z)^2 conj(mu_t(J(z))) for |z|>1.
The value on the circle is immaterial, and the extension vanishes on an entire neighborhood of it. The reflected support is still in a fixed compact planar set K, because the original support avoids zero. Reflection is real-linear in the coefficient and preserves the sup norm, so
nu_t=t A# + O(t^2) in L-infinity and L^p,
with A# the same reflection of A. A# is smooth with compact support.

Use the standard principal plane solution of the Beltrami equation (normalized z+O(1/z) at infinity) in the Cauchy/Beurling representation:
psi_t=z+C(k_t),  k_t=(I-nu_t B)^(-1) nu_t.
Here C is the Cauchy transform with partial_bar C(k)=k and partial C(k)=B k; B is the Beurling transform. Fix p>2. The Beurling operator is bounded on L^p; for sufficiently small |t|, ||nu_t||_infty ||B||_(p->p)<1/2. The Neumann inverse has norm at most 2, so ||k_t||_p=O(|t|) and
||k_t-t A#||_p <= ||nu_t-t A#||_p + ||nu_t||_infty ||B|| ||k_t||_p = O(t^2).
The equation k_t=nu_t(1+B k_t) shows k_t vanishes outside K. These are actual estimates for the coefficients of the principal solution, not a presumed differentiability theorem for nonlinear solution families. The usual L^2 principal representation agrees with the L^p series: the terms are supported in K, L^p convergence implies L^2 convergence there, and the L^2 inverse is unique.

For h supported in K, the Cauchy kernel gives a uniform bound
||C(h)||_infty <= C_(K,p) ||h||_p:
split its integral into |z-w|<=1 and >1; Holder on the first piece integrates |z-w|^(-p') with p'=p/(p-1)<2, and the second piece is bounded by the finite area of K to the power 1/p'. Thus on the plane
psi_t(z)=z+t C(A#)(z)+O(t^2)
uniformly. C(A#) is continuous and has distributional partial_bar derivative A#; its restriction to D has derivative A. This is the only analytic solution-family estimate used.

## 3. Exact disk normalization

Normalize
eta_t(z)=(psi_t(z)-psi_t(0))/(psi_t(1)-psi_t(0)).
The denominator is 1+O(t), nonzero for small t. The normalization is conformal, so eta_t has the same coefficient and fixes 0,1,infinity.

The chain rule for J eta_t J gives its coefficient (z/conj z)^2 conj(nu_t(J(z))), which equals nu_t(z) by construction. J exchanges zero and infinity and fixes one, so J eta_t J has the same three fixed points. Uniqueness of the normalized sphere MRMT solution gives eta_t J=J eta_t. Therefore eta_t maps S^1 onto S^1, and its fixing zero forces eta_t(D)=D.

The uniform expansion on the closed disk is
eta_t(z)=z+t U(z)+O(t^2),
U(z)=C(A#)(z)-C(A#)(0)-z[C(A#)(1)-C(A#)(0)].
In D partial_bar U=A distributionally. Because eta_t preserves the unit circle, Re(conj(z) U(z))=0 on |z|=1. This follows by expanding |eta_t(z)|^2=1 to first order, not by differentiating a boundary extension of f.

## 4. Explicit desired velocity and automorphism correction

Define on the closed disk
V(z)=(chi(z)-1)P(z)+conj(c) z^3/(1-z conj(d)).
This is smooth: the apparent singularity at d in the first term vanishes locally and the second term is holomorphic near the closed disk. Direct differentiation gives partial_bar V=A. On S^1, chi=0 and the second term equals z^2 conj(P(z)); consequently Re(conj(z)V(z))=0.

The difference V-U has vanishing distributional partial_bar derivative and is continuous on the closed disk. By the Weyl lemma for the Cauchy-Riemann operator it is holomorphic in D. The boundary condition gives Re((V-U)(z)/z)=0 on S^1. For a holomorphic W continuous on the closed disk write its Taylor coefficients a_n. The boundary Fourier coefficients of W/z have indices >=-1 (from Cauchy formula and radial limiting). The identity W/z+conj(W/z)=0 forces a_n=0 for n>=3, a_2=-conj(a_0), and a_1 purely imaginary. Thus
V-U=a-conj(a)z^2+i b z
for some a in C,b in R. Add W0 to this generator, giving a new pair a',b'. The explicit disk automorphism
M_t(z)=exp(i b' t)*(z+t a')/(1+t conj(a') z)
has first-order derivative V-U+W0 on the closed disk. Set theta_t=M_t composed with eta_t. It is an actual disk homeomorphism with the same Beltrami coefficient as g_t, since M_t is conformal. It satisfies theta_t(z)=z+t(V(z)+W0(z))+O(t^2) uniformly on the disk.

Stoilow factorization makes f_t=g_t composed with theta_t^{-1} holomorphic. No new 0/1 fibers occur because theta_t is a bijection and g_t has exactly the old fibers. At each old mark theta_t is conformal locally (mu_t=0 on its neighborhood) and g_t=f, so all local orders are preserved. The new points are theta_t(p), yielding the claimed velocity. This proves the classical local realization conditional only on the stated standard Beltrami/complex analysis theorems.

## 5. Application and adversarial checks

At a fixed radius minimizer, realized radial velocities on the active set form the image of the real-linear map (c,a0,b0)->(Re(conj p*(V(p)+W0(p))))_p. If some velocity is strictly negative on every active mark, continuity keeps all inactive marks inside the radius and the expansion strictly decreases the active ones for small positive t. This contradicts minimality. The finite-dimensional separation gives nonnegative weights of sum one annihilating the entire image. Automorphism velocities imply (1-r^2) times the barycenter is zero, so sum lambda_p p=0. Since all active marks have modulus r<1, no singleton support exists.

At an active mark, chi=0 and multiplication of V(p) by conj(p) gives radial velocity
-Re[c*(conj(p)/(p-d)-r^2 conj(p)^2/(1-d conj(p)))].
Annihilation for every c gives exactly Q(d)=0 of R17 §5. No factor r is missing: the formula uses the derivative of the squared radius divided by two. For d=0 it remains valid since d is not a mark, and r>0 follows from the two nonempty disjoint finite fibers. The reflected support avoids zero even when d=0. No boundary omission of 0 or 1 needs a positive margin; g_t is exactly unchanged off a compact interior set. No uniformity across configurations or critical-point separation is claimed.

R59A eliminates both the auxiliary smooth flow of R48 and the use of a general differentiable-dependence theorem for normalized MRMT solutions. It still depends on classical MRMT, principal solution and Beurling boundedness, distributional Cauchy transform, Weyl lemma and Stoilow. The checked R38/R53 finite optimality algebra is available downstream; the analytic realization is not yet a Lean theorem and must be independently reviewed. A mathematical release cannot count this note alone as R59 closure.

References for standard inputs: Astala, Iwaniec and Martin, Elliptic Partial Differential Equations and Quasiconformal Mappings in the Plane (Princeton, 2009), principal solution/Beurling transform; Ahlfors and Bers, Riemann's mapping theorem for variable metrics (Ann. of Math., 1960); standard Stoilow factorization. See also https://doi.org/10.3934/cpaa.2018018 for principal solutions.

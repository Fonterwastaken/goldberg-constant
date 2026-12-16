# R59D — explicit reflected first variation and connection to actual G1 minimizer

Status: classical analytic refinement of R59A, not an independent review or a kernel proof. This eliminates the need for the auxiliary Weyl lemma / boundary Fourier classification in the first-order normalization. It does NOT prove MRMT or supply a completed Lean realization. The local surgery, principal-solution expansion, and finite stationarity argument of R59A remain in force.

## 1. Actual surgery and its first-order coefficient

Let f be the actual admissible simple-(2,1) extremal, d an unmarked critical point obtained from its actual zero-free factor and a uniform logarithmic-derivative bound < 1 (R43 and R64G1Integration). Choose chi supported in a small disk around d, equal to one near d, avoiding all marks and other critical points. Set P=c/(z-d), g_t=f+t chi f'P. As in R59A the perturbation is removable at d, agrees with f near all marks, and changes no marked fibre for small t. The coefficient is supported on the transition annulus and satisfies mu_t=t A+O(t^2) in L-infinity and L^p, A=partial_bar(chi P) there, zero elsewhere. The support avoids zero even if d=0.

Reflect the coefficient with J(z)=1/conj z:
A#(z)=A(z) inside, (z/conj z)^2 conj A(J z) outside, zero near the circle. The reflected family nu_t has the same first-order expansion. The principal plane solution psi_t=z+C(k_t) has k_t=t A#+O(t^2) in L^p, p>2, via the Neumann equation k_t=nu_t(1+B k_t), and hence psi_t=z+t C(A#)+O(t^2) uniformly. See R59A for the support and Cauchy-transform estimates.

## 2. Explicit normalized vector field; no boundary Fourier classification

Define on the closed disk the smooth field
V(z)=(chi(z)-1)P(z)+conj(c)*z^3/(1-z conj(d)).
It satisfies partial_bar V=A. On S^1 the second term is z^2 conj(P(z)), so V is tangent: V(z)=-z^2 conj(V(z)). It is holomorphic near zero (support of A avoids zero) and on a whole annular neighborhood of S^1, where chi=0.

Choose the disk-automorphism generator W(z)=a-conj(a)z^2+i b z, where a=-V(0) and b=-Im(V(1)+a-conj(a)). Both V(1) and a-conj(a) are purely imaginary, so the normalized field N=V+W satisfies N(0)=N(1)=0. The field W is tangent and holomorphic; hence N has the same partial_bar derivative A and is tangent too.

Extend N to the plane by E=N on |z|<=1 and
E(z)=-z^2 conj(N(1/conj z)) on |z|>1.
The inner and outer formulas are holomorphic on overlapping annuli near the circle (extend N by its rational formula there). They agree on S^1 by tangency, so by the identity theorem they agree throughout the overlap. In particular E is smooth globally, not just continuous with a distributional boundary defect. Off S^1 the chain rule gives partial_bar E=A# (on the exterior, the derivative of J contributes -1/conj(z)^2 and cancels the leading minus sign).

Since N is holomorphic near zero and N(0)=0, write N(z)=b1 z+b2 z^2+O(z^3). Then E(z)=-conj(b1)z-conj(b2)+O(1/z) at infinity. Put
F(z)=E(z)+conj(b1)z+conj(b2).
F is smooth, partial_bar F=A#, and F=O(1/z). Cauchy–Pompeiu on a large disk and passage to infinity give F=C(A#): the boundary Cauchy integral vanishes since F=O(1/R), and the area integral stabilizes because A# is compactly supported. No distributional Weyl lemma or boundary Fourier coefficients are required.

Evaluating at 0,1 gives C(A#)(0)=conj(b2), C(A#)(1)=conj(b1)+conj(b2). Consequently the derivative of the normalized principal map eta_t=(psi_t-psi_t(0))/(psi_t(1)-psi_t(0)) is EXACTLY N:
C(A#)(z)-C(A#)(0)-z(C(A#)(1)-C(A#)(0))=N(z) on the disk.

Normalized MRMT uniqueness and coefficient reflection imply eta_t commutes with J and maps the disk onto itself. For any desired disk automorphism generator W0, postcompose eta_t with
M_t(z)=exp(i b' t)*(z+t a')/(1+t conj(a') z),
where W0-W=a'-conj(a')z^2+i b' z. Its derivative is W0-W. Thus the resulting actual disk homeomorphism theta_t has first derivative V+W0, with the same coefficient as g_t. Smooth straightening (R59C) or classical Stoilow gives f_t=g_t composed with theta_t^{-1}, preserving all marked fibres and local multiplicities. This recovers the exact realized variation of R59A with a more explicit normalization.

## 3. Application at the actual extremal and exact rotation-invariant contradiction

Use Goldberg's extremal existence (recalled in Bergweiler–Eremenko, introduction) for the classical global proof, or R47/R52 compactness for a standalone G1 infimum. If A2<mu, the published Corollary 5.2 reduces the actual extremal to one of the three monodromy profiles. Theorem 1.5 excludes q=2. The R56 finite-core argument excludes (3,1) and all collisions in (3,2) below 51/2000; R57 is needed for five distinct marks. If those exclusions hold, the remaining extremal has two distinct simple zeros and a simple 1-point, and is G1.

The actual uniform Fourier estimate (<.8) gives a critical point d outside the marks via R43/R52. For each c and automorphism direction W0 the variation above is actual, so the derivative of squared radius at every active mark p is 2 Re(conj p*(V(p)+W0(p))). If all active derivatives were negative, the new radii would be strictly smaller for small positive t; inactive marks remain inside by continuity. Separation of the joint real-linear velocity image gives one system of nonnegative weights summing to one, annihilating both directions. The automorphism direction gives sum lambda_p p=0; the c direction gives Q(d)=0 as in R59A. Normalize by p/r and d/r (r>0). The kernel identity R59B is valid even at d=0. R36 stationary interior gives |d|<r, since |r*d|<1. The support cannot consist of one point (barycenter) or two points (R53 two-support lemma), so it consists of all three marks, all active, with positive weights. Rotate by the conjugate of the normalized singleton 1-point to apply R53 to the coordinates u,v,1. Rotation does not change the norm of the sum of inverse differences; no separate assumption of real-symmetric source or a separation margin is needed. R53 and R17Collision give r*|1/(d-a)+1/(d-b)|>.99 in the original coordinates.

At the actual critical point, local equality with f=(z-a)(z-b)H gives H'/H=-(1/(d-a)+1/(d-b)); R64G1Integration states this using the actual Configuration, not a supplied stationary record. The uniform Fourier bound gives r*|H'/H|<.8 because r<51/2000. Contradiction.

## 4. Honest proof status

The new contribution is the explicit reflected-field normalization, including the exact affine correction read from the expansion at zero. This is a classical local realization proof conditional only on the stated standard analytic theorems (MRMT, principal Cauchy/Beurling representation, Cauchy–Pompeiu and straightening), not a new unproved geometric inequality. It has not been kernel-checked or independently reviewed. The actual compactness in Lean, actual modular/interval integration, actual G8 cancellation certificate and actual Beltrami family in Lean remain open. No change to the original model, gate counts or publication criterion.

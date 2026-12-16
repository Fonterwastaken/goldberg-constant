# R26 — smooth small-Beltrami construction and moving normalization

Status: classical analytic proof of the local variation lemma using standard Fourier/Sobolev facts, not a Lean proof of the lemma or Goldberg's conjecture. This replaces the need for general MRMT, nonlinear Ahlfors–Bers dependence and Stoilow in R17 §5. The global modular and Jensen certificate soundness obligations are unchanged.

## 1. Local surgery and smooth coefficient

Let f be holomorphic in D, p_i its finitely many marked points (zeros and 1-points), and d a nonmarked critical point. Choose a smooth real cutoff chi equal to 1 near d and supported in a disk compactly contained in D, avoiding all marks and other critical points. Choose the transition support away from zero (if d is nonzero choose the whole support away from zero). Put P(z)=c/(z-d) and g_t=f+t chi f'P, with t real. The singularity f'P is removable; g_t is smooth, holomorphic off the transition, and equals f near each mark. Compactness of the perturbation support ensures no new marked points for small t. On the transition f' is bounded away from zero, hence mu_t=(partialbar g_t)/(partial g_t) is smooth, compactly supported, and
mu_t=t nu+O(t²) in W^{2,infinity}, nu=partialbar(chi P) on the transition and zero elsewhere. Derivatives through order two obey the remainder estimate by differentiating the smooth quotient with denominator bounded away from zero. Reflect across J(z)=1/conj(z) by mu_t(z)=(z²/conj(z)²) conj(mu_t(J(z))) outside D. This has fixed compact support K away from the circle and zero. The same W^{2,infinity} expansion holds globally, with nu reflected in the same way.

## 2. Construct the straightening by a small linear contraction

Work on H²(R²)=W^{2,2}, with the norm given by the square sum of L² norms of weak derivatives up to order 2. The Beurling transform S has unit-modulus Fourier multiplier away from the origin. Plancherel and commutation with derivatives make S an isometry on this H² norm. Leibniz's rule gives
||mu_t S h||_{H²} <= C ||mu_t||_{W^{2,infinity}} ||h||_{H²}.
The constant is independent of t. For sufficiently small t the operator norm is less than 1/2. The Neumann series defines the unique h_t in H² satisfying h_t=mu_t+mu_t S h_t. The equation gives support in K. Since K is fixed,
||mu_t||_{H²}=O(|t|), ||mu_t-t nu||_{H²}=O(t²).
Consequently ||h_t||_{H²}=O(|t|) and ||h_t-t nu||_{H²}=O(t²).

Use C h(z)=1/pi integral h(w)/(z-w) dA(w). For h supported in K, C h is bounded: split into |z-w|<1 and its complement, bounding the first by 2||h||_infinity and the second by ||h||_1/pi. It is O(1/z) at infinity. Distributional differentiation gives partialbar C h=h and partial C h=S h (with the convention S=partial C). The Sobolev embedding H²(R²) into continuous bounded functions follows directly by Cauchy–Schwarz in Fourier space since integral (1+|xi|²)^(-2) dxi is finite. Thus both distributional derivatives are continuous bounded functions, so C h is C¹ (e.g. mollify and pass to locally uniform limits). In particular
||C h||_{C¹} <= C_K ||h||_{H²}.
Set G_t=id+C h_t. It satisfies partialbar G_t=mu_t partial G_t and G_t=id+t C nu+O(t²) in the uniform C¹ norm. For sufficiently small t the real derivative of G_t-id has norm <1 everywhere. G_t is injective by the global Lipschitz bound and surjective by applying the contraction mapping theorem to z -> y-(G_t(z)-z). The inverse function theorem makes it an orientation-preserving C¹ diffeomorphism. It is holomorphic near infinity and extends to a sphere diffeomorphism fixing infinity. No general measurable Riemann mapping theorem is needed in this small smooth case.

## 3. Direct moving normalization, no infinitesimal disk automorphism correction

Define U(z)=(chi(z)-1)P(z) on the plane, extended as zero near d. Define
V(z)=U(z)-z² conj(U(J(z))).
The reflected expression is smooth at zero because U=-P near infinity. On D this equals the R17 field (chi-1)P+z² conj(P(J(z))). On the circle Re(conj(z)V(z))=0. The Wirtinger chain rule gives partialbar V=nu with the reflected coefficient from §1. For large z, U is holomorphic at zero and the reflected term has growth at most quadratic; hence V is holomorphic near infinity apart from a pole of order at most two. Let Q be its polynomial part there (degree <=2). The Cauchy–Pompeiu formula on expanding circles, or the distributional Cauchy identity followed by Liouville, yields V=C nu+Q: V-Q decays at infinity, and the difference with C nu has zero partialbar and is entire. The distributional step here can also be proved directly by Cauchy–Pompeiu for the smooth V on finite circles.

Choose distinct q_1,q_2,q_3 on the unit circle and define q_i(t)=(q_i+t V(q_i))/|q_i+t V(q_i)|. Since V is tangent, q_i(t)=q_i+t V(q_i)+O(t²). Let M_t be the unique Möbius map taking G_t(q_i) to q_i(t). By the explicit cross-ratio formula, M_t=id+t Q_1+O(t²) on compact sets of the plane for a polynomial Q_1 of degree <=2. Matching the three velocities gives Q_1(q_i)=V(q_i)-C nu(q_i)=Q(q_i); hence Q_1=Q. The normalized map psi_t=M_t G_t has derivative V at every mark, not only modulo disk automorphisms.

The reflection J psi_t J has the same smooth coefficient as psi_t and the same three prescribed images. Two sphere diffeomorphisms with equal Beltrami coefficient differ by a conformal postcomposition (Wirtinger chain rule), hence a Möbius map. Equality at the three q_i forces that map to be identity. Therefore psi_t preserves the circle and, since psi_t(0) tends to zero, its interior. On D, the chain rule gives partialbar(g_t composed with psi_t^{-1})=0, so this is holomorphic. Near each mark both psi_t and g_t are holomorphic, and psi_t has nonzero derivative. Thus exact marked multiplicities are preserved; the new marks are precisely psi_t(p_i). This proves the claimed first-order realization without Stoilow or nonlinear parameter-dependence.

Disk automorphisms can still be composed with this family to realize their infinitesimal fields simultaneously. Since c is arbitrary and the explicit V is real-linear in c, the radial velocity set used in R17 is a real subspace. At a minimizer no vector in it is strictly negative on all active marks. The finite-dimensional separating-hyperplane argument gives the weights, and the stationary identity follows as in R17 §5.

## 4. Verification and limitations

Run 49731967385 at 06329912: R23Analytic, R24ShortCertificate and R24MuBarrier compiled and printed only propext, Classical.choice, Quot.sound (or subsets). R23Weights failed to parse the reserved lambda token; R24Factorization failed on missing topology notation scope. This commit corrects both reported issues; further errors may surface after elaboration. The exact arithmetic stage passed. The full build, dependency audit and unconditional publication gate did not pass.

The proof above is classical mathematics, not an independently reviewed or kernel-checked theorem. Required Lean inputs include the Fourier multiplier construction of S, derivative identities of C, H² algebra estimates and Sobolev embedding, smooth reflected coefficient, inverse and conformal composition. They are substantially more specific than the entire MRMT theory. Separate remaining gates: exact mu comparison, compactness/minimizer and modular covering/deck identification, full Fourier/Jensen series soundness and exclusions in Configuration, final equality and independent review. Do not equate any arithmetic or build pass with those gates.

Reference for the global target: Bergweiler–Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), arXiv:1111.2296, Theorems 1.4–1.5 and 3.1. R26's local lemma does not claim novelty or priority for standard small-coefficient Beltrami theory.

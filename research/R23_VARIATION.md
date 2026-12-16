# R23–R24 — explicit first variation via compact-support principal solutions

Status: mathematical proof refinement and partial Lean development. The eight selected upstream foundation theorems compiled and passed their axiom audit (run 49688482653). The general convex modular-lift theorem also compiled with standard axioms in run 49690195880; the annulus specialization failed at a redundant simp. R22 word enumeration reached its three standard-axiom printouts but a misplaced documentation comment caused compilation failure. Both concrete errors are corrected in this revision. New modules still require their own successful CI. There is no unconditional Goldberg theorem.

## 1. Remove the nonlinear differentiable-dependence black box in R17 §5

Let g_tau=f+tau chi f'P, with P=c/(z-d), chi the cutoff of R17. The critical point d need not be simple. Choose the transition annulus to avoid 0 (if d=0 the inner disk contains 0); the marks and the unit circle are disjoint from the support. On the transition annulus f' is nonzero and the Beltrami coefficient is
 mu_tau = tau f' P partialbar(chi) / [f' + tau partial_z(chi f'P)].
It vanishes elsewhere. Thus mu_tau=tau nu+O(tau²) in L-infinity for real tau near zero, with nu=partialbar(chi P), supported in a fixed compact K0 in the disk away from zero and all marks. The radius and the compact support may depend on f,d; no uniform bound is required for first variation.

Reflect mu_tau across the circle: for J(z)=1/conj(z), set mu_tau(z)=(z²/conj(z)²) conj(mu_tau(J(z))) for |z|>1. This follows by the Wirtinger chain rule for J composed on both sides. The extended coefficient is invariant under reflection in this sense; it has fixed compact support K=K0 union J(K0) and its first-order coefficient is the corresponding reflected nu. The expansion persists uniformly because the reflection multiplier has absolute value one.

Use the principal solution G_tau on the plane, G_tau(z)=z+C h_tau(z), where C is the Cauchy transform normalized to decay at infinity and h_tau=mu_tau(1+S h_tau), S the L²-isometric Beurling transform. The usual compact-support principal solution construction supplies h_tau in L^p for some p>2 and supported in K, hence in L². Alternatively solve the L² contraction equation and identify it by uniqueness of the L² fixed point. In L²,
 ||h_tau|| <= ||mu_tau||_2/(1-||mu_tau||_infty)=O(|tau|),
 ||h_tau-tau nu||_2 <= ||mu_tau||_infty ||h_tau||_2 + ||mu_tau-tau nu||_2=O(tau²).
These estimates follow directly from the equation and the isometry of S. They apply to the genuinely nonlinear family mu_tau, not only to a family of the form tau*mu. The generic norm estimate is implemented in R23Analytic.lean.

For every compact set off K, the Cauchy kernel is uniformly bounded in L²(K), by positive distance and finite area. Therefore
 G_tau(z)=z+tau C nu(z)+O(tau²)
uniformly there, in particular at all marked points, zero and any three distinct points on the unit circle. This argument requires no differentiability of the family in the support.

Normalize by the unique Möbius map M_tau sending the images of three fixed circle points under G_tau to those same points. They remain distinct, and the explicit cross-ratio formula gives M_tau=id+tau times a polynomial vector field of degree at most two+O(tau²) locally away from infinity. The normalized map psi_tau=M_tau∘G_tau solves the same Beltrami equation on the sphere and fixes the three circle points. J∘psi_tau∘J has the same coefficient and normalization; uniqueness up to Möbius postcomposition implies equality. Thus psi_tau preserves the circle and, since psi_tau(0) tends to zero, preserves its inside for small tau. Stoilow gives an admissible holomorphic g_tau∘psi_tau^-1 on the disk, with all marked points exactly transported (the pole of the sphere map is outside the disk). This uses the measurable Riemann mapping theorem and Stoilow, not a differentiation theorem for normalized disk solutions.

The first-order field W=C nu+the polynomial just described has distributional partialbar W=nu on the plane; on the circle its radial component is zero by differentiating |psi_tau|²=1 there. On the disk compare with the explicit V=(chi-1)P+z² conj(P(1/conj z)) of R17. Both solve the same inhomogeneous Cauchy-Riemann equation, so their difference is holomorphic (distributional Weyl lemma). The Cauchy transform of the smooth compactly supported nu is smooth (or use the standard solution of the inhomogeneous Cauchy-Riemann equation), and both fields extend continuously across the circle. Their difference is tangent to the circle and has the usual form a-conj(a)z²+i b z. Postcompose by the associated disk-automorphism flow to realize V at all marked points. This proves precisely the velocity assertion needed by R17 without the full nonlinear Ahlfors–Bers differentiable dependence theorem. All analytic facts about principal solutions, reflection, normalized Möbius composition, and Stoilow are still to be connected in Lean; the argument is not an independently refereed proof.

## 2. Finite variation and positive Fourier deficits

R23Weights attempts the finite-dimensional separation step explicitly using the geometric Hahn–Banach theorem. Given a real submodule V of the finite radial-velocity space with no strictly negative vector, it derives nonnegative normalized weights annihilating V. This is a genuine theorem about every such subspace, not a new assumed stationary equation. The actual realization of the radial velocities is still section 1's analytic obligation.

R23Analytic also supplies the annulus omission/holomorphy hypotheses directly from Configuration, the Neumann error norm estimate, the norm-integral inequality for positive Fourier deficits, and the exact geometry of the pseudohyperbolic distance used in Poisson–Jensen. These are parts of R23/R24, not the full Fourier certificate soundness theorem.

## 3. Remaining gates

The R21B five-word route replaces the finite-core and Dubinin proof obligations. To finish R25, Lean still needs the monodromy/deck identification and trace theorem, the exact two-point cutoff, the full analytic minimizer/variation construction, the modular product and Fourier series/tail soundness chain, and the concrete G1/G8/extra profile inequalities in the actual model. The release theorem must not take these as hypotheses. No independent referee report exists. Do not announce a verified solution.

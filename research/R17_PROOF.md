# Goldberg's conjecture: an analytic-computational proof candidate (R15–R17)

**Status.** This is a complete candidate argument for the equality, assembled for independent mathematical review. It uses classical theorems and explicit exact arithmetic certificates. No new conjectural geometric inequality is assumed; nevertheless, the original analytic arguments and their use of classical inputs have not been independently refereed or fully kernel-checked in Lean. Do not treat successful Python checks or a conditional Lean theorem as verification of the full proof, or as confirmation of priority.

## 1. Statement and proof dependencies

Let D be the open unit disk. An admissible holomorphic function f:D→C has finitely many zeros and 1-points, with positive distinct total multiplicities m,n. Its radius is the maximum modulus of those marked points. A₂ is the infimum of these radii. Let μ be the exact constant in Bergweiler–Eremenko, *Goldberg's constants*, J. Anal. Math. 119 (2013), arXiv:1111.2296, Theorems 1.4–1.5: their two-point covering h has a double zero and a simple 1-point, radius μ, and every admissible function with exactly two distinct marked points has radius at least μ. The goal is A₂=μ.

We use the exact bound μ<r₀=51/2000 from `MU_CUTOFF.md` and `check_mu.py` (not the rounded numerical value of μ). In Section 8 below we give a short derivation of the reduction to G1=(2,1,3) and G8=(3,2,5), where the third entry counts distinct points. Section 9 of this note invokes the standalone G8 proof `G8/PROOF.md`, with its regenerated exact certificates. The new Sections 2–7 close G1 by combining a uniform estimate on the analytic part of log f with a quasiconformal first-variation equation. In particular we do not need the Clark-measure, critical-distance, Farey-rotation, or moduli search arguments in earlier drafts.

Classical external inputs: the modular λ uniformization and product formula; the trace estimate and slit modulus bound in BE Theorems 3.1, 1.2 and proof of 1.3 (the latter uses Dubinin's symmetrization); BE Theorems 1.4–1.5 and conformal representation of μ; Montel, Hurwitz, Rouché, argument principle, Schwarz–Pick, Gauss–Bonnet, cyclic covering theory, Stoilow factorization/measurable Riemann mapping theorem and Ahlfors–Bers differentiable dependence of normalized Beltrami solutions. Their uses are detailed below.

## 2. R15A: exact monodromy reduction and uniformization for (2,1)

Write A=[[1,2],[0,1]], B=[[1,0],[-2,1]], with their actions in PSL(2,R). These correspond to positive simple loops around 0 and 1 under the modular λ uniformization. For an admissible f with two zeros and one 1-point counted with multiplicity, all within radius r₀, the image of the round annulus r₀<|z|<1 has a cyclic word of abelianization (2,1). It is nonperipheral, since peripheral powers have indices (k,0), (0,k), or (k,k), up to signs. Its absolute trace is at least twice the cyclically reduced word length by BE Theorem 3.1, and is 2 modulo 4 by the determinant-one condition in Γ(2).

Choose three radial slits from zero to radius r₀ containing all marked points, adding rays if necessary. By the Dubinin estimate in BE §5 the resulting annulus satisfies

  2π mod ≥ log(1/r₀)+(2/3)log(1+sqrt(1-r₀⁶)) > 3.76.

If the absolute trace were ≥14, the modulus upper bound from the cyclic target cover would give 2π mod ≤ π²/acosh(7)<3.76. (A degree-one holomorphic map of normalized period-one strips cannot increase the strip width: the imaginary part averaged over a period equals the source height plus a constant.) Thus the only possible absolute traces are 6 and 10; the cyclic word length is at most 5 and is odd. Exact enumeration of cyclically reduced words of length 3 or 5 with abelianization (2,1) gives signed traces -6 and -38 respectively (`check_geometry.py`). Indeed the length-3 word is cyclically AAB. At length 5 an extra A and A⁻¹ cannot occur in a cyclically reduced word with only one B; an extra B and B⁻¹ forces the B⁻¹ to have A on both sides, giving a rotation of AB⁻¹ABB. Hence, after conjugation, the word is A²B, represented by

  W = [[7,-4],[2,-1]],   L = 2 acosh(3).

Set a=√2 and T(w)=2+a(i exp(Lw)-1)/(1+i exp(Lw)). It is a conformal equivalence from |Im w|<h_t=π/(2L) onto the upper half-plane and T(w+1)=W T(w). Define the period-one holomorphic function

  H_targ(w) = log(λ(T(w))) - 4π i w = Σ A_n exp(2π i n w).

The logarithm exists on the simply connected strip; choose it real at w=0. Periodicity follows from the winding number 2. Since T(-conj w)=4-conj T(w) and λ(4-conj τ)=conj λ(τ), the coefficients A_n are real. This symmetry concerns the fixed *target* function, not an assumption that f is real-symmetric.

### Certified target coefficients and tails

Write q=exp(π i T). The standard product is

  λ=16q ∏_{j≥1} [(1+q^{2j})/(1+q^{2j-1})]^8.

For |y|≤2/5, take -1/2≤x≤1/2 by periodicity of Re H_targ. Then

  Im T(x+iy)= 2a cos(Ly)/(exp(Lx)+exp(-Lx)-2 sin(Ly)).

Here exp(L/2)+exp(-L/2)=6. The exact comparisons in `cert_modular_g1.py` give .055<Im T<120 and |q|<.85. Using |log|1+q^j||≤|q|^j/(1-|q|^j) gives |Re H_targ|<700. Let B_n(y) be the nth Fourier coefficient of Re H_targ on height y. For n>0,

  2 B_n(y)=A_n exp(-2π n y)+ A_-n exp(2π n y).

Solving at y=±2/5 and using |B_n|≤700 gives

  |A_±n| ≤ 1400 exp(-4πn/5)/(1-exp(-8πn/5)) < 1500 (.082)^n.       (2.1)

For the explicit enclosures of A_n, |n|≤16, sample y=±1/20, x=i/128−1/2, i=0,...,127. The exact interval evaluation gives Im T>.34 and |q|<.35 there. Sum 100 terms of log|λ|=log16−π Im T+8Σ_{j≥1}(-1)^j log|1+q^j|. The omitted product-log tail is <10^-22 by the geometric estimate in the certificate. The Fourier coefficient envelope on these lines is 1500(.113)^|n| for n≠0; the alias error of the discrete Fourier calculation for |n|≤16 is at most 3000(.113)^(128−16)/(1−.113^128)<10^-45. The constant 4π y in Re H_targ affects only the mean and cancels in the average of the two means. Solve the two equations to enclose A_n, round outward to 10^-12. The integer-interval code uses scale 10^42 and explicit remainders for exp, log, sine, cosine and square root. It regenerates `modular_coefficients.json` before the next test. No numerical sample is treated as an exact Fourier coefficient.

For completeness, the parallel certificate `cert_modular_one.py` computes the 33 coefficients for log(1−λ(T(w)))−2πiw using 1−λ=∏_{j odd}[(1−q^j)/(1+q^j)]^8. These coefficients are not required for the decisive derivative estimate. This avoids burdening the proof with unnecessary moment constraints for the singleton.

## 3. R15B: all moments and a uniform bound on the analytic logarithm

Write R₀=√r₀. On the round annulus r₀<|z|<1 use z=R₀ exp(2πiw), with |Im w|<h_s=log(1/r₀)/(4π). The lifted map to the target strip has F(w+1)=F(w)+1. Rotating the source sets the real part of the mean of F−w to zero. Write F=w+it+δ(w), with δ periodic of mean zero and t real. By averaging the upper and lower height restrictions, |t|≤ε=h_t−h_s< E=.15359.

Put ζ=exp(2πiw), s=exp(−2πt), and u(ζ)=2πiδ(w). Solve for the positive and negative Fourier modes from the two nonnegative harmonic deficits h_t−Im F on y=h' and h_t+Im F on y=−h', where 0<h'<h_s. Each nonconstant Fourier coefficient is bounded in absolute value by the mean deficit ε'∓t, with ε'=h_t−h'. Explicitly the coefficients of Im δ are (δ_n exp(−2πny)−conj δ_-n exp(2πny))/(2i). Solving the two linear equations and letting h'→h_s gives, for n≥1,

  |u_n| ≤ 4π[(ε+t)R₀^n+(ε−t)R₀^(3n)]/(1−R₀^(4n)),
  |u_-n| ≤ 4π[(ε−t)R₀^n+(ε+t)R₀^(3n)]/(1−R₀^(4n)).             (3.1)

The Laurent series g of log(f(R₀ζ)/ζ²) consequently equals, up to a constant integer multiple of 2πi which we choose to be zero,

  g=A₀−4πt+2u+Σ_{n≠0} A_n s^n ζ^n exp(nu).                        (3.2)

This follows from the lift and the definition of H_targ. The choice of additive logarithm constant has no effect on derivatives or nonconstant Fourier modes.

Now factor f(z)=(z−a₁)(z−a₂)H(z), where H is holomorphic and zero-free throughout D, including the coinciding-zero case with multiplicities. Choose a holomorphic log H. Let α_i=a_i/R₀. Then on |ζ|=1 the *entire* negative Laurent part of g is

  g_-n=−(α₁^n+α₂^n)/n, n≥1.

Indeed log(1−α_i/ζ)=−Σ α_i^n ζ^-n/n, and the analytic log H(R₀ζ) contributes no negative modes. All two-zero moments p_n=α₁^n+α₂^n satisfy p₀=2, p₁=α₁+α₂ and p_{n+2}=(α₁+α₂)p_{n+1}−α₁α₂ p_n. Thus the whole sequence, not just its first few terms, is accounted for by the exact Laurent projection. In particular the positive modes g_j are precisely the Taylor coefficients of log H(R₀ζ), j≥1. It follows that

  r₀ |H'(z)/H(z)| ≤ Σ_{j≥1} j |g_j| R₀^j   for |z|≤r₀.          (3.3)

### Exact certificate for (3.3)

Set R=.159688>R₀, E=.15359, U=.76, σ=2.63, q₀=.082, b=.47, M=1500. From (3.1) the full Wiener (sum of absolute Laurent coefficients) norm of u is at most

  4π(2E)/(1−R⁴) [R/(1−R)+R³/(1−R³)] < U.

Also max(s,1/s)<σ and q₀ σ exp(U)<b. All these inequalities are certified with exact rational exponential and π bounds in `check_derivative.py`. Truncate to |n|≤16 in target modes, |n|≤12 in u and Taylor degrees k≤24 in exp(nu). With u_tr denoting the truncated u, its error norm is at most

  U_tail=4π(2E)/(1−R⁴)[R^13/(1−R)+R^39/(1−R³)].

The total omitted Wiener norm of g is bounded by the sum of

  E_A=2M b^17/(1−b),
  E_U=U_tail [2+2M b/(1−b)²],
  E_K=Σ_{1≤|n|≤16} |A_n| σ^|n| (|n|U)^25/[25! (1−|n|U/26)].

The first follows from (2.1), the second from the exponential difference inequality in the Wiener algebra (integrate along the line segment from u_tr to u), the third from the absolutely convergent exponential Taylor tail. These give e<.02; the rational bound used is 3380009/200000000 rounded up to 10^-9 in the log. The truncated expression has norm <3000. Since jR^j decreases for j≥1, the truncation error contributes at most R e to (3.3), while the positive tail j>12 of the truncated expression is bounded by 3000·13 R^13.

Cover the entire closed t interval [-E,E] by 64 adjacent closed intervals. On each use (3.1) with appropriate t endpoints and E in place of ε, and the interval bound for s^n. Let V_k(j) be an upper bound on the magnitude of the jth coefficient of (u_tr)^k/k!. Starting at V₀(0)=1 and zero elsewhere, form V_k=(V_{k−1}*U_coeff)/k, where U_coeff is the nonnegative majorant of (3.1); the code rounds each result upward at scale 10^60. For each k,j apply the triangle inequality to (3.2) with |A_n|·max s^n·|n|^k V_k(j−n) and, for k=1, the contribution 2V₁(j). Include the base terms, the tails and error described above. All terms are nonnegative rational upper bounds. The greatest bound among the 64 intervals, rounded upward to 10^-6, is 569283/1000000. In particular the exact checker establishes the uniform analytic bound

  **r₀ |H'(z)/H(z)| < 3/5 on |z|≤r₀.**                            (3.4)

It holds for every admissible (2,1) function with marks within radius r₀, whether or not its two zeros coincide. Nothing here assumes extremality, a separation margin, or an exact decimal approximation to μ.

## 4. Critical point existence without any geodesic-rotation argument

Suppose f has two distinct simple zeros and a simple 1-point, of radius r<r₀. Choose r<ρ<r₀. On |z|=ρ,

  z f'/f=z/(z−a₁)+z/(z−a₂)+z H'/H.

Each of the first two terms has real part >1/2 since |a_i/z|<1. The last has absolute value <3/5 by (3.4). Therefore the real part is positive on the whole circle. It has winding number zero and f has winding number 2, so f' has winding number 2−1=1. The argument principle yields a critical point d in |z|<ρ (exactly one counted with multiplicity there). As all three marks are simple, d is not a mark. This direct proof replaces the earlier rotation-index computation.

## 5. R15C: a first-variation equation at a simple-profile minimizer

Assume there is a function in G1 with r<μ. We first justify existence of a radius minimizer within G1. Take a minimizing sequence with marks inside a fixed r₁<μ<1. Montel on r₁<|z|<1 gives subsequential spherical convergence. A finite constant other than 0 or 1 forces both indices to vanish on an intermediate circle; constants 0 or 1 force one index to vanish; a constant infinity forces the two indices equal by Rouché. All contradict (2,1). A nonconstant meromorphic limit has no poles on the annulus (boundedness on a small circle around a hypothetical pole and maximum modulus rule it out). Uniform convergence on intermediate circles then gives locally uniform convergence on D by the maximum principle for differences. Rouché and Hurwitz preserve the two total multiplicities and localize all limiting marks inside the limiting radius. Opposite-label collisions are impossible. If the two zeros coincide, BE Theorem 1.5 gives radius ≥μ, contradiction. Thus a minimizing f in G1 exists, with 0<r<μ.

Choose the critical point d from Section 4. The following variation works for every nonmarked critical point of any all-simple radius minimizer; we give the full argument since it is the pivotal analytic step.

Let χ be a smooth real cutoff supported in a small disk around d containing no marks or other critical points, χ=1 near d. For c∈C put P(z)=c/(z−d). The perturbation

  g_τ=f+τ χ f'P,  τ real near 0,

is holomorphic near d because f'P is removable, holomorphic off the support, and quasiregular on the transition annulus for small |τ| because f' is bounded away from zero there. Its marked points and multiplicities are unchanged: it equals f off a compact set avoiding the marks, and on that compact set |f| and |f−1| have positive minima. Its Beltrami coefficient is zero outside the transition annulus and differentiable at τ=0 in L∞ with derivative ∂̄(χP) on the transition, zero elsewhere.

By the measurable Riemann mapping theorem and Stoilow factorization, there are quasiconformal self-homeomorphisms ψ_τ of D, ψ₀=id, for which g_τ composed with ψ_τ⁻¹ is holomorphic. For the normalized choice obtained by reflection across the unit circle and fixing three boundary points, Ahlfors–Bers differentiable dependence yields a first-order vector field V₀, tangent to the circle and satisfying ∂̄V₀=∂̄(χP) (extended by zero at d). The derivative is well-defined at the marks and near the circle, which lie away from the support of the Beltrami coefficient. The following explicitly smooth vector field solves the same equation:

  V(z)=(χ(z)−1)P(z)+z² conj(P(1/conj z)).

At d the first term vanishes locally; the second extends holomorphically to D, including z=0. At the circle the radial component of V is zero because χ=0 there. Thus V−V₀ is a holomorphic vector field tangent to the unit circle, necessarily an infinitesimal disk automorphism: it has form a−conj(a)z²+i b z (a complex, b real), as follows by equating Fourier coefficients of its radial component on the circle. Postcomposing ψ_τ with the corresponding small disk automorphism realizes V as the derivative of the straightening map. The holomorphic admissible function then has marked points ψ_τ(p) (with the adjusted ψ_τ), of first derivative V(p). An arbitrary linear combination of such a variation and infinitesimal disk automorphisms is also realizable by choosing c and the automorphism simultaneously. No uniform boundary margin for f at 0 or 1 is needed.

Let the active marks be the p with |p|=r. The real vector space of their radial velocities Re(conj p·V(p)) and those of disk automorphisms does not meet the strictly negative orthant: if it did, small positive τ would move every active point strictly inwards while inactive ones stay inside r, contradicting minimality. By elementary finite-dimensional separation, there are common weights λ_p≥0, sum λ_p=1, annihilating the radial velocity of every such variation. Discard zero weights, call k the size of the support. Automorphism fields a−conj(a)p² imply Σ λ_p p=0, since their real radial component is (1−r²)Re(conj p·a). Hence k≥2.

At the support points χ=0. For P=c/(z−d), radial annihilation for all complex c gives exactly

  Q(d)=Σ_p λ_p [conj p/(p−d) − r² conj(p)²/(1−d conj p)]=0.        (5.1)

To check the reflection term, conj(p)·p² conj(P(1/conj p)) = r²p² conj(c)/(1−p conj d), whose real part equals that of c r² conj(p)²/(1−conj(p)d). This checks the sign and factor r² in (5.1).

### Solving the stationary equation (including collision limits)

Set u_i=p_i/r, t=d/r, and

  G(t)=Σ λ_i (1+t conj u_i)/(1−t conj u_i),
  B(t)=(G(t)−1)/(G(t)+1).

Using the vanishing first moment Σ λ_i conj u_i=0, direct algebra gives

  Q(rt)=[G(t)−G(r²t)]/(2t²),                                     (5.2)

with the removable extension at zero. For |t|≥1 away from the marked poles, Re G(t)≤0, while Re G(r²t)>0 because |r²t|=r|d|<1. Thus (5.1) implies |t|<1. G has positive real part inside the disk and purely imaginary boundary values off the poles. B extends analytically across the unit circle, including the simple poles of G, where B=1. It is a rational inner function of degree at most k, hence a finite Blaschke product (divide by its finite Blaschke product of zeros and use the maximum principle on the quotient and its reciprocal). The mean and first moment show B(0)=B'(0)=0. Its degree is exactly k: B(u_i)=1 at k distinct points, and a rational function of degree less than k cannot have that many preimages of 1 unless constant.

If k=2, B(t)=η t², |η|=1. Since G=(1+B)/(1−B), equation (5.2) has no zero in |t|<1: the quotient (B(t)−B(r²t))/t² equals the nonzero constant η(1−r⁴) and the other factors are nonzero. This also covers t=0. Hence k=3. All three marks lie on |z|=r, and all three are in the positive-weight support. In this case

  B(t)=η t² (t−a)/(1−conj(a)t), |a|<1.

Comparing the monic polynomial for B(t)=1 with roots u₁,u₂,u₃ gives

  a=u₁+u₂+u₃.                                                   (5.3)

The stationary equation, including the removable quotient at t=0, is equivalent to

  −r² conj(a)t² + C t − a=0,
  C=(1+r²+r⁴+r²|a|²)/(1+r²).                                    (5.4)

This follows by canceling t² in B(t)−B(r²t), cross-multiplying the denominators and dividing by 1−r⁴. If a=0, t=0. Otherwise put t=κa. The real quadratic P(κ)=−r²|a|²κ²+Cκ−1 has P(0)<0 and P(1)=r⁴(1−|a|²)/(1+r²)>0. It has a real root 0<κ<1, and the product of its two roots is 1/(r²|a|²); the second gives |t|>1. Therefore this first root is the unique root compatible with |t|<1. Moreover

  e=1−κ = P(1)/(C−r²|a|²(1+κ))
      ≤ r⁴(1−|a|²)/(1−2r²) < 10^-6(1−|a|²).                    (5.5)

For a=0 take κ=1, e=0. The inequality and all subsequent comparisons hold uniformly, with no division by the separation of marked points. The factors 1−2r² are positive since r<r₀.

## 6. R16: global contradiction at a G1 minimizer

Rotate so the singleton 1-point has normalized coordinate 1, and the two zeros have coordinates u,v of modulus 1. The normalized critical point is t=κa, where a=1+u+v and |a|<1 by (5.3). Put D_u=1+u, D_v=1+v. Neither is zero (otherwise |a|=1), and

  t−u=D_v−ea,   t−v=D_u−ea.

The reverse triangle inequality gives 1−|a|²≤2|a−u|=2|D_v|, and also ≤2|D_u|. Thus (5.5) gives |ea|≤δ|D_u| and |ea|≤δ|D_v| for δ=10^-5. We claim the collision-uniform lower bound

  | 1/(t−u)+1/(t−v) | > 99/100.                                  (6.1)

Here is a full case analysis. For any nonzero D=1+unit complex number, Re(1/D)=1/2, since Re D=|D|²/2. If both |D_u|,|D_v|≥1/4, each inverse changes by at most δ/[(1−δ)|D|]≤4δ/(1−δ) upon replacing D by D−ea. The real part of their sum is therefore ≥1−8δ/(1−δ)>99/100. If the smaller modulus is <1/4 and the larger ≥1/2, the reverse triangle inequality bounds the magnitude of the sum below by 4/(1+δ)−2/(1−δ)>99/100. Finally if the smaller modulus is <1/4 and the larger <1/2, then Re a=−1+(|D_u|²+|D_v|²)/2<0. Since e≥0,

  Re(1/(D−ea)) = Re(D−ea)/|D−ea|² ≥ 1/[2(1+δ)²].

Adding yields >99/100. These cases are exhaustive; all scalar comparisons are exact in `check_geometry.py`. In particular the argument remains valid arbitrarily close to a same-label collision, or to an opposite-label antipodal configuration. It does not merely prove a fixed-separation estimate.

At the critical point d=rt the logarithmic derivative of f vanishes. The factorization in Section 3 gives

  0=f'(d)/f(d)=1/(d−ru)+1/(d−rv)+H'(d)/H(d).

Consequently (6.1) forces r|H'(d)/H(d)|>99/100. But |d|<r<r₀ and (3.4) gives r|H'(d)/H(d)|<3/5. Contradiction. Thus **G1 contains no function of radius strictly below μ**. The collision case itself was already covered by BE Theorem 1.5. We have not tried to prove a strict uniform gap above μ for the simple profile: in fact its infimum equals μ, as explained next.

## 7. Exactness for the G1 infimum

A double-zero extremal h of radius μ is known by BE Theorem 1.4. For s<1 tending to 1 with s>μ, h(sz) is holomorphic past the closed disk, with all marked points still inside the disk and neither 0 nor 1 on its boundary. Add a sufficiently small generic complex constant to split the double zero into two simple zeros, retaining the simple 1-point. Rouché preserves both total multiplicities, and the exceptional constants are the finitely many relevant critical values on a compact neighborhood of the double point. As s→1 and the perturbations→0, their radii tend to μ. Thus the infimum in the simple G1 profile is μ. Our proof of the lower inequality did not need to approximate μ to arbitrary decimal accuracy.

## 8. R17: short analytic reduction of all other multiplicities

For reference, the following repeats only the parts of the earlier R1/R3 work needed for the global proof. Let N=m+n, after swapping labels m>n. The BE trace theorem gives ℓ≥2 acosh(N*) for the outer geodesic of the punctured disk X, where N*=N for odd N and 2N−3 for even N. The additional BE trace result gives the length lower bound 2 acosh(7) for (4,1). The ordinary round-annulus upper modulus and Dubinin slit lower bound give, respectively,

  r≥exp(−2π²/ℓ),
  log(1/r)+(2/q)log(1+sqrt(1−r^(2q))) ≤ 2π mod(A),

where q≥2 is the number of distinct marks and A is the disk minus the radial segments. For N≥6 except 7, N*≥9. The exact arithmetic check in `check_reduction.py` excludes these N for r≤.026. For N=7 or (4,1) use ℓ≥2 acosh(7), q≤7 and mod(A)≤π/ℓ, which excludes these too. Thus only (2,1), (3,1), (3,2) remain at this cutoff. Two-point configurations are covered by BE Theorem 1.5.

### Finite-core area lemma (the only earlier new geometric estimate required)

For any conformally embedded annulus A in the outer class of X, with outer geodesic γ of length ℓ, the inequality is

  mod(A) ≤ [π/2+arctan(2π(q−1)/ℓ)]/ℓ.                           (8.1)

Proof: X has outer funnel F and finite-area core C, with q cusps and one geodesic boundary. By Gauss–Bonnet, area(C)=2π(q−1). Lift A injectively to the cyclic cover Y associated with the outer loop, since π restricted to the lift is the original inclusion. In Fermi coordinates x modulo 1 and u real, Y has metric du²+ℓ²cosh²u dx². The flat conformal cylinder coordinate is v=arctan(sinh u)/ℓ, |v|<π/(2ℓ), and the area weight is ℓ² sec²(ℓv). Write S for the lifted annulus. By parametrizing it conformally as a flat cylinder of circumference 1 and height mod(A), every horizontal circle winds once in Y, thus has flat length ≥1; Cauchy–Schwarz and integration give mod(A)≤flat area(S).

The positive half-cylinder of Y maps isometrically onto the funnel F. For *any* point of S over F, distance |u| to the axis upstairs is at least the funnel coordinate of its projection. The flat-to-hyperbolic area ratio upstairs, 1/(ℓ²cosh²u), is therefore bounded by the same ratio for the corresponding positive-half-cylinder point. Since the projection is injective on S, flat area of the portion of S over F is at most π/(2ℓ). This also handles negative-half-cylinder points that happen to project to F. The portion over C lies in the negative half-cylinder and has hyperbolic area at most 2π(q−1). For a set there of flat area b, its hyperbolic area is at least that of the strip −b<v<0, by monotonicity of the area weight with distance from the axis (exchange equal flat-area parts). Hence ℓ tan(ℓb)≤2π(q−1), or b≤arctan(2π(q−1)/ℓ)/ℓ. Adding proves (8.1).

For N≥4, ℓ≥2 acosh(5). When q≤4, the right side of (8.1) increases in q and decreases in ℓ. Use the Dubinin bound and the exact `check_reduction.py` comparisons to derive r>.026, a contradiction at r≤.026. Therefore only G1 and G8 remain for any strict counterexample to A₂=μ, using μ<r₀=.0255. Notice that none of the later cusp-collar refinements are needed. The preceding reductions depend only on the finite-core lemma and the explicitly cited classical results. The script is the R3 exact rational checker; its G1 numerical lower bound is unnecessary here.

## 9. G8 and conclusion of the combined proof

The G8 case is addressed by the separate proof `G8/PROOF.md`. For (3,2) it determines the monodromy A²BAB and derives a global contradiction by the modular Fourier expansion, the first negative Laurent moment and Poisson–Jensen. The exact certificates `G8/cert_modular_exact.py` and `G8/check_jensen.py` regenerate the coefficient table and cover all 64 closed shift intervals. The necessary lower bound is >3.49 and the computed upper bound is <3.45 (largest rounded-up value 3.385545). No open moduli or Clark inequality is an input. We reran both scripts when assembling this release. The G8 proof is a separate analytic-computational candidate, not independently reviewed.

If A₂<μ, an admissible function of radius <μ exists by the definition of infimum. Interchange labels so m>n. Section 8 reduces it to G1 or G8; Section 6 excludes G1, and the G8 proof excludes G8 below r₀>μ. This is impossible. Conversely the known two-point extremal h gives A₂≤μ. The assembled candidate conclusion is

  **A₂=μ** (μ is the exact constant of BE Theorem 1.4, approximately 0.0252896).

The decisive new step is the combination of (3.4) and (6.1): it treats all geometric configurations at a hypothetical G1 minimum and is uniform at collisions. It does not require independent computer enumeration of a variable moduli space.

## 10. Verification and review gates

Run `python3 verify_all.py` in the release root; no external Python libraries are needed. See `MU_CUTOFF.md` for the analytic derivation of μ<.0255; the rational certificate is `check_mu.py`. `check_reduction.py` checks the scalar consequences of Section 8, not the geometry. The G1/G8 coefficient certificates use interval arithmetic with explicit Taylor bounds; the derivative and Jensen checks cover full shift intervals. All numerical comparisons are exact rational/integer assertions. Python does not certify the analytic premises or the derivation that turns these computations into mathematical theorems.

The accompanying Lean code (in the GitHub project) targets the collision-uniform inverse estimate and selected algebraic implications, including the final inference given analytic obligations. Check the actual R17 CI status. Full formalization of the quasiconformal first variation, finite-core area lemma, modular Fourier projection and interval-series certificate is not complete. Independent expert review, especially of Section 5 and the rigorous numerical enclosure chain, is the next required step before claiming a solved open problem or submitting a preprint. No external publication or priority claim is made by this release.

References: W. Bergweiler and A. Eremenko, *Goldberg's constants*, Journal d'Analyse Mathématique 119 (2013), arXiv:1111.2296. L. Ahlfors and L. Bers, *Riemann's mapping theorem for variable metrics*, Annals of Mathematics 72 (1960), 385–404. Standard modular λ product (theta-function product identities), Herglotz/Fourier elementary theory, and classical hyperbolic covering geometry as described above.
## Repository reproduction update

The readable G1 certificate source is under `research/G1/`. Run `bash research/verify_r17.sh` from the repository root for the seven decisive arithmetic programs; the optional `cert_modular_one.py` is not necessary and is only in the local review package. G8 is in `research/g8-jensen-certificate.zip` with its proof in `research/R14D_G8_JENSEN.md`. The R3 and mu scripts are in `archive/R3/verify.py` and `research/check_mu.py`. The first binary G1 transfer failed its hash check and was replaced by plain source. No claim of full Lean verification is made.

### Optional shorter arithmetic certificate

The same exact checker with only four closed shift intervals gives upper bounds (rounded upward) 0.949932, 0.494107, 0.439264, 0.675452. Thus the weaker derivative estimate < 24/25 is already enough against the stationary bound > 99/100. `research/G1/check_four_boxes.py` verifies this with exact fractions. This may simplify a future Lean soundness proof. The stronger 64-interval bound < 3/5 remains the primary result. Neither numerical test proves the analytic enclosure theorem in Lean.

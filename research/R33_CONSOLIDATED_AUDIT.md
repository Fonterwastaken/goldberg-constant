# R33 — consolidated classical proof obligations and fixed monodromy

Status: independent *internal* re-derivation of several mathematical bridges, not external peer review or a complete Lean solution. The global deck theorem is new Lean source pending compilation.

## Fixed deck transformation (no pointwise choice gap)

Let U={log r<Re w<0}. The audited lift theorem gives holomorphic F:U→D with lambda(F(w))=f(exp w). Use the Cayley map to obtain H:U→upper half-plane. Write p=2 pi i. Then lambda_H(H(w+p))=lambda_H(H(w)). Choose w0∈U. The fibre-orbit theorem provides gamma∈Gamma(2) with H(w0+p)=gamma H(w0). The two continuous maps H(w+p) and gamma H(w) are lifts of the same map f(exp w) through the covering lambda_H, and agree at w0. The uniqueness-of-lifts theorem on the connected strip U gives H(w+p)=gamma H(w) for every w∈U. This proves one fixed monodromy matrix; no differentiation of a varying group element is required. GlobalDeck.lean implements this construction using the actual ConfigurationLift.

To connect the matrix to the winding numbers, take w=w0+2 pi i t, t∈[0,1]. Its exponential describes the positively oriented intermediate circle. The lift ends at gamma H(w0); hence gamma (modulo ±I) represents the loop in the target fundamental group. Choose positive generators A and B as in BE; the argument principle gives abelianization (zeroMass,oneMass). A peripheral power has indices (k,0),(0,k),(k,k) up to orientation. The given masses are positive and distinct, so the matrix is hyperbolic. The published BE trace estimate and the existing exact enumeration yield the five words in R21B. Formalizing the winding-to-word correspondence and the trace theorem remains open.

## General finite zero factorization

If the distinct zeros are a in Z with orders k_a>0, set P(z)=prod_(a∈Z)(z-a)^k_a. Off Z define H=f/P. Around a∈Z the HasOrder data give f(z)=(z-a)^k_a h_a(z), h_a(a)≠0. Choose a smaller neighborhood excluding every other zero; the product P_a(z)=prod_(b∈Z,b≠a)(z-b)^k_b is nonzero there. Then H=h_a/P_a on the punctured neighborhood, so define H(a)=h_a(a)/P_a(a). This constructs a holomorphic, nonvanishing H on the disk. Nonvanishing follows off Z from the exact zero set and at a from the local order data. No global branch assumption is needed. The simply connected disk then admits a holomorphic logarithm of H.

Normalize the enclosing radius to R0=sqrt(r0), with f_s(z)=f(R0 z), normalized zeros alpha_a=a/R0, and H_s the corresponding nonvanishing factor. With multiplicities, the finite Blaschke quotient is G=f_s/B=R0^m H(R0 z) prod_(a∈Z)(1-conj(alpha_a)z)^k_a. It is analytic and nonzero on a neighborhood of the closed unit disk, since R0<1 and |alpha_a|≤R0<1. Thus the hypotheses of PoissonBridge are genuinely consequences of Configuration, not extra assumptions.

## Exact Fourier projection and harmonic formula

On |z|=1 the periodic logarithm of f_s(z)/z^m equals a logarithm of R0^m H(R0 z) plus sum_a k_a log(1-alpha_a/z), up to a constant integer multiple of 2 pi i. The Taylor series of log(1-w) converges absolutely for |w|<1; since all |alpha_a|≤R0<1, this gives every negative coefficient
g_(-j)=-sum_a k_a alpha_a^j/j.
The positive coefficients are exactly those of log H(R0 z). All series converge absolutely on the unit circle, by a slightly larger annulus of holomorphy. For |beta|<1 the Poisson extension of the real part is
P(beta)=Re g0+Re sum_(j>=1)(g_j+conj(g_-j)) beta^j,
by integrating the absolutely convergent geometric Poisson kernel. At a 1-point, the Blaschke identity from R32 gives
P(beta)=-sum_a k_a log rho(alpha_a,beta).
The pseudohyperbolic inequality is already kernel-checked as jensen_distance_bound in R23. At |beta|≤R0 it yields the lower bound m log((1+r0)/(2R0)). The negative-mode contribution to the upper bound is at most sum_(j>=1)m R0^(2j)/j ≤ m r0/(1-r0).
For G1, differentiate the positive Taylor series on |z|≤r0, strictly inside its disk of convergence, yielding r0|H'/H|≤sum_(j>=1)j|g_j|R0^j. These arguments explain the analytic target of the exact certificates without silently assuming the Poisson/Jensen input.

## Minimizer and the t=0 stationary case

For the mathematical assembly one may use Goldberg's published global attainment theorem, cited in the BE introduction. Alternatively the fixed-profile compactness proof in R17 works: Montel on a fixed outer annulus, constant limits excluded by the two winding counts (including infinity, where f and f-1 have equal winding), poles excluded by maximum modulus on surrounding circles, convergence extended through the disk by maximum modulus, and multiplicities preserved by Rouche. A collapsed same-label pair produces a two-point map with radius≥mu, impossible under the strict counterexample assumption.

R26's perturbation uses a smooth coefficient of compact support. Its first-order field V is tangent on the boundary and realized by the normalized diffeomorphism. The stationary weights result is now compiled in R23Weights. At every nonmarked critical point the equation Q(d)=0 is valid. In R17 equation (5.2) the quotient is interpreted at t=0 by its analytic extension, not by dividing by zero: expanding G(t)=1+2 sum_(j>=2) M_j t^j, Q(0)=(1-r^4)M_2. With two supported marks the barycenter forces equal weights at antipodal points and M_2 is a unit complex number, so t=0 is impossible. With three supported marks the rational expression for B(t) gives the polynomial relation (5.4) including t=0, by cancellation of t² as a polynomial identity, then continuation. Its scalar root-shift and collision estimates have been kernel-checked separately. This audit confirms that no nonzero lower bound on |t| or on the separation of marked points is used.

## Consolidated conditional conclusion and boundaries

The candidate classical proof uses the published two-point characterization and exact cutoff MU_CUTOFF, the five-word classification (or Corollaries 5.1–5.2 with the slit shortcut), the three coarse Jensen exclusions in round/PROOF, the (3,2) cancellation certificate R14D, and the G1 variation plus derivative certificate R17/R26. If all analytic uses and exact interval calculations are correct, a strict global minimizer below mu is impossible, giving A₂≥mu; the opposite inequality is immediate from inclusion of the two-point class.

This is an assembled classical proof candidate, not an unconditional formal proof. In particular formal construction of H/G from arbitrary HasOrder, Fourier coefficient extraction and full interval/tail soundness, trace and winding identification, exact cutoff in the model and the Cauchy/Beurling variation realization still need Lean implementations and verification. The equality cannot be certified by the already compiled algebra alone. The R31 theta exact-arithmetic stage passed in run 49737950484; R30/R32 and this new R33 bridge still require observed compilation. No scientific priority or independent review is established.

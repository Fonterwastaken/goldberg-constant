# R21B — round-annulus-only reduction, with three additional Jensen exclusions

Status: complete alternative reduction argument in the analytic-computational candidate, not independently reviewed or fully formalized. Exact integer-interval and rational certificates have run locally. This bypasses R17 Section 8's finite-core area lemma and all Dubinin radial-slit estimates. The G1 variational argument and the exact cutoff for the two-point infimum remain necessary. No claim that the conjecture has been independently verified.

## 1. Classification from the round annulus only

Let f be admissible, label counts m>n>0, all marks within r0=51/2000. Interchanging f and 1-f permits this labeling. The monodromy W of the annulus r0<|z|<1 has abelianization (m,n), so it is nonperipheral and hyperbolic. Use the standard modular lambda covering, generators A=[1,2;0,1], B=[1,0;-2,1], as in Bergweiler–Eremenko (BE). Let L=2 acosh(|tr W|/2). On period-one strips, the annular lift satisfies F(w+1)=F(w)+1. Mean imaginary part is the source height plus a constant; thus log(1/r0)/(4 pi)<=pi/(2L). In particular r0>=exp(-2 pi²/L).

The exact checker establishes exp(-pi²/acosh(9))>r0, so |tr W|<18. All traces in Gamma(2) are 2 mod 4 up to sign, and the nonperipheral condition excludes |tr|=2. Hence |tr W|<=14. BE Theorem 3.1 bounds the cyclically reduced word length by |tr W|/2<=7. This is precisely the finite word classification in BE Corollary 5.1; the Python certificate also enumerates every cyclically reduced word of length 3 through 7, with the full alphabet A,A^-1,B,B^-1, positive distinct ordered abelianization and absolute trace <=14.

Up to cyclic permutation the five words are:
  AAB       (2,1), trace -6
  AAAB      (3,1), trace -10
  AABAB     (3,2), trace 10
  AAAAB     (4,1), trace -14
  AABABAB   (4,3), trace -14.
No assumption on distinct marks is used. This is a finite classification of the target monodromy, not a new trace theorem.

## 2. Three new cases

The (3,2) case is covered by R14D, using its same Fourier/Jensen argument with the word already determined here. The G1 estimate of R17 also applies with the word AAB already determined here. For the other three words, take the positive-trace PSL representatives
  [11,-6;2,-1], [15,-8;2,-1], [19,-16;6,-5].
Their axes have centers c=3,4,2 and radii a=sqrt(6),sqrt(12),sqrt(4/3), respectively. The positive half traces k are 5,7,7. Set L=2 acosh(k) and T(w)=c+a*(i exp(Lw)-1)/(1+i exp(Lw)). This conjugates unit translation to the target monodromy on the strip |Im w|<pi/(2L), since the attracting fixed point is c+a and the multiplier is exp(-L).

The periodic logarithm H_targ(w)=log(lambda(T(w)))-2m pi i w has coefficients A_j. Its real part is even in x because T(-conj w)=2c-conj T(w) and c is an integer. A logarithm branch may have a nonzero constant imaginary part (in particular for odd c); subtract that constant. Then all coefficients are real and A0 is the mean of the real part. This harmless choice does not affect the logarithmic potential or nonconstant Laurent coefficients.

On |y|<=Yenv use periodicity to take |x|<=1/2. Then
 Im T=2a cos(Ly)/(exp(Lx)+exp(-Lx)-2 sin(Ly)).
The denominator is between 2-2 sin(L Yenv) and 2k+2. The checker uses Yenv=1/4 for k=5, 1/5 for k=7. It verifies |Re H_targ|<300 from the standard product
 lambda=16q prod_(j>=1)[(1+q^(2j))/(1+q^(2j-1))]^8, q=exp(pi i T).
Solving for the two Fourier coefficients at y=±Yenv gives |A_±j|<=600 exp(-2pi j Yenv)/(1-exp(-4pi j Yenv)), j>=1. The rational envelopes are M q0^j with (M,q0)=(640,.208) or (660,.285), respectively.

At y=±1/20, calculate the real logarithm of the product with 160 terms and an explicit tail <10^-22; use 128 equally spaced x values. The checked Fourier envelope yields alias error <10^-40 for the 33 modes |j|<=16. Solve the two equations to get exact intervals with width <=2*10^-12. The script cert_extra.py implements this with outward integer rounding and elementary Taylor enclosures. The use of a discrete transform is justified by the uniform alias bound, not a sampling assumption.

## 3. Coarse Wiener bound sufficient for these cases

Let R0=sqrt(r0), z=R0 exp(2pi i w), zeta=exp(2pi i w). Rotate the source so F=w+it+delta(w) with periodic delta of mean zero and real t. Put s=exp(-2pi t), u=2pi i delta. The same two-line positive-harmonic-function calculation as R17 §3 gives |t|<=epsilon=pi/(2L)-log(1/r0)/(4pi), and
 |u_j| <= 4pi[(epsilon+t)R0^j+(epsilon-t)R0^(3j)]/(1-R0^(4j)),
 |u_-j| <= 4pi[(epsilon-t)R0^j+(epsilon+t)R0^(3j)]/(1-R0^(4j)).
For k=5 use E=.05063, U=.26, sigma=1.376, b=.38; for k=7 use E=.00622, U=.031, sigma=1.04, b=.31. The exact checks show epsilon<E, ||u||_1<U, max(s,1/s)<sigma, q0 sigma exp(U)<b.

Let g be the Laurent logarithm of f(R0 zeta)/zeta^m. Up to an irrelevant imaginary constant,
 g=A0-2m pi t+m u+sum_(j!=0) A_j s^j zeta^j exp(j u).
The base sum with exp(j u) replaced by 1 has zero mean. The Wiener norm of its perturbation is at most
 W0=sum_(1<=|j|<=16) |A_j| sigma^|j| (exp(|j|U)-1) + 2M b^17/(1-b).
This follows from the exponential Taylor series in the Wiener algebra. Thus Re g0<=A0+2m pi E+W0.

For |beta|<=R0, the positive weighted sum of the base modes is at most
 Pos0=sum_(1<=j<=16)|A_j| sigma^j R^j+M b^17/(1-b), R=.159688>R0.
Since the perturbation and m u have total norm at most W0+mU, their positive weighted sum is <=R(W0+mU).

Factor f(R0 zeta) by its m normalized zeros alpha_i with multiplicities; its nonvanishing analytic factor has no negative Laurent coefficients. Consequently g_-j=-sum_i alpha_i^j/j. The contribution from negative coefficients to the harmonic extension at beta is <=m r0/(1-r0).

The Poisson extension P(beta) of log|f(R0 zeta)| on |zeta|=1 therefore satisfies
 P(beta)<=A0+2m pi E+W0+Pos0+R(W0+mU)+m r0/(1-r0).
At any normalized 1-point, Poisson–Jensen gives
 P(beta)=-sum_i log |(beta-alpha_i)/(1-conj(alpha_i) beta)|
 >=m log((1+r0)/(2R0)) > m*(349/300).
The last comparison uses exp(349/300)<(1+r0)/(2R), verified exactly.

The rational bounds from check_extra.py are:
 (3,1) upper < 2.003733, lower > 3.49.
 (4,1) upper < -2.418607, lower > 4.653333333...
 (4,3) upper < 4.260246, lower > 4.653333333...
This excludes all three profiles at radius <=r0. The calculation does not partition the shift parameter or use the first-moment cancellation of R14D: the crude global bound suffices.

## 4. Alternative global assembly

Suppose A2<mu. By definition of infimum choose an admissible f of radius r<mu<r0 (exact cutoff MU_CUTOFF.md). The round-annulus classification in section 1 gives one of the five words. Section 3 and R14D exclude four of them, leaving only (2,1). If there are two distinct marked points then the radius is >=mu by definition of the two-point infimum (or BE Theorem 1.5). Otherwise it is G1, excluded by R17 §§3–6. The explicit two-point witness gives A2<=mu. Thus the same conjectural equality follows in this analytic proof candidate without the finite-core area lemma or Dubinin.

R14D and R17 still include their own original slit-based word selection; in this alternative proof simply replace those word-selection paragraphs by section 1. The remaining analytic arguments start after the word is fixed and do not depend on the slit estimate. The exact mu cutoff proof is unchanged. The round-annulus width argument, the BE trace result and modular covering theory remain external analytic inputs in the Lean formalization; the new proof is not an unconditional Lean theorem.

## Reproduction

Run python3 cert_extra.py then python3 check_extra.py in research/round/. Both scripts use Python standard library only. Exact coefficient regeneration and all three comparisons passed locally. The first attempted alias envelope .39 for k=7 was too small; the final .4 is verified before use. This is a corrected rigorous numerical enclosure, not a heuristic fit.

Reference: Bergweiler–Eremenko, Goldberg's constants, arXiv:1111.2296, Theorem 3.1 and Corollary 5.1.

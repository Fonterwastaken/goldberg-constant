# R55C/D — branch-independent classical Fourier/Jensen proof for the fixed (3,1) monodromy

Status: classical derivation for the fixed monodromy, not a new unconditional Lean theorem. The 22 actual modular sample intervals still await the kernel-only R55B job. This note does not close a gate. It removes an unnecessary dependency on choosing a symmetric logarithm branch and on computing the winding of the target function before the Fourier calculation.

## 1. Fixed target and the winding-free coefficient construction

Write W=[[11,-6],[2,-1]], a=sqrt(6), c=3, L=2 log(5+sqrt(24)), H=pi/(2L). Define T(w)=c+a(i exp(Lw)-1)/(1+i exp(Lw)), on |Im w|<H. The map i exp(Lw) is a conformal bijection from this strip onto the upper half-plane (argument in (0,pi)), and the real fractional linear map following it is an automorphism of the half-plane. Direct conjugation gives T(w+1)=W T(w), since the two fixed points are c+-a and the multiplier at the attracting one is exp(-L)=(5+sqrt24)^(-2). W lies in Gamma(2). Thus P(w)=lambda(T(w)) is holomorphic, nonzero and period one on the target strip.

The strip is simply connected, so choose a holomorphic logarithm K of P. The difference K(w+1)-K(w) takes values in 2 pi i Z; continuity and connectedness show it is the constant 2 pi i k for some integer k. Let H0(w)=K(w)-2 pi i k w. This is holomorphic and periodic. The real part is log|P(w)|+2 pi k Im w. No choice of k or additive imaginary constant is needed to recover its nonzero modes or the real part of its constant coefficient.

Let C_n(y)=integral_0^1 H0(x+iy) exp(-2 pi i n x) dx. The already checked strip height theorem (FourierHeight.lean, goldberg_fourier_height) says C_n(y)=exp(-2 pi n y) A_n for a unique A_n=C_n(0). For the real function U(x,y)=log|P(x+iy)|, define B_n(y)=integral_0^1 U(x,y) exp(-2 pi i n x) dx. For n!=0 the linear height term has zero integral. Since 2 Re H0=H0+conj(H0), direct integration, using conjugation and the opposite exponential, gives

2 B_n(y)=exp(-2 pi n y) A_n+exp(2 pi n y) conjugate(A_-n).     (C1)

This identity does not assume a convergent Laurent series. It follows directly from the actual Fourier integrals.

For every x,y in the strip, T(-conj w)=6-conj(T(w)). The theta formula has real coefficients in q, so lambda(-conj tau)=conj(lambda(tau)), and its 2-periodicity gives lambda(6-conj tau)=conj(lambda(tau)). Consequently U(1-x,y)=U(-x,y)=U(x,y). Substitution x->1-x in the defining integral gives B_n(y)=B_-n(y); because U is real, B_-n(y)=conj(B_n(y)). Thus every B_n(y) is real. Use (C1) at y=Y and y=-Y for any Y>0 inside the strip. Taking imaginary parts yields E^-1 Im A_n - E Im A_-n=0 and E Im A_n-E^-1 Im A_-n=0, E=exp(2 pi nY)>1 for n>0. The determinant E^2-E^-2 is strictly positive, so both imaginary parts are zero. This obtains real A_n for n!=0 WITHOUT a branch symmetry premise.

For n>0 the two equations then give exactly the existing R49 inverse:
A_n=2(E B_n(-Y)-B_n(Y)/E)/(E^2-E^-2);
A_-n=2(E B_n(Y)-B_n(-Y)/E)/(E^2-E^-2).
Also Re A_0=(B_0(Y)+B_0(-Y))/2 because the unknown linear height term cancels.

## 2. Absolute convergence and aliasing from the actual integrals

The classical R49 pointwise modular envelope is |log|lambda(tau)||<=pi max(Im tau,1/Im tau)+log128. For Yenv=1/4, the real-axis periodicity permits |x|<=1/2, and the explicit imaginary-part formula gives .137<Im T<31 (exact arithmetic checked in R50). Thus |U|<300 on the two lines; no bound on k is needed. The coefficient integrals satisfy |B_n(+-Yenv)|<=300. The inversion gives
|A_+-n|<=600/(exp(2 pi nYenv)-exp(-2 pi nYenv))
 <=640(.208)^n.
This is the actual Fourier coefficient envelope, derived without using the unproved Laurent representation as a premise.

For every fixed height strictly inside +/-Yenv, the coefficients of H0 on that line are absolutely summable by this exponential envelope. Regard the continuous periodic function as a continuous map on AddCircle 1. Mathlib's has_pointwise_sum_fourier_series_of_summable (Mathlib/Analysis/Fourier/AddCircle.lean, pinned db584cd6d46c92f209a44c0f1c829460d327499d) gives the actual pointwise series. Equivalently, classical Laurent expansion of H0 under zeta=exp(2 pi i w) gives the same coefficients by the Cauchy formula. The real function U therefore also has the absolutely convergent Fourier series on the sample lines y=+-1/20. Its nonzero coefficients have |B_j|<=640(.29)^|j|, by (C1), the envelope and .208 exp(2 pi/20)<.29.

For N=20 the normalized complex DFT at mode n differs from B_n by the sum of coefficients B_(n+lN), l!=0. The roots-of-unity filter and finite-sum/tsum exchange were already checked in R36. For |n|<=8, the positive and negative omitted progressions start at absolute index >=12. Their sum has modulus <=2*640*.29^12/(1-.29^20). That is exactly the R50/R55 alias budget; it follows from absolute summability, not a numerical sampling assumption. Since U is even, the DFT is real and is exactly 1/20 times the cosine sum over i=0,...,10, with endpoint weights one and all interior weights two. This explains why 22 samples suffice.

The scalar R55 replay has checked all 22 proposed intervals (width 10^-4), then the cosine sums, alias inflation, inverse equations and all 17 coarse R51 bounds. In particular Re A_0<=-1.7 and the nonzero magnitudes are bounded by the R51 lists. This part is arithmetically reproduced; formal kernel connection of the point boxes to the actual lambda values remains in progress.

## 3. Identify the target winding only after a genuine source lift exists

Now suppose an actual admissible f has zero mass m=3, one mass n=1, all marks at radius <=r0=51/2000, and a lift to this fixed positive oriented monodromy W (up to Gamma(2)-conjugacy). This is a geometric premise, not part of the numeric certificate. On the round annulus r0<|z|<1 let R0=sqrt(r0), z=R0 exp(2 pi i w), source half-width h=log(1/r0)/(4 pi). The lift gives a holomorphic F into the target strip with F(w+1)=F(w)+1 and f(z)=P(F(w)). A logarithm of f(z) on the source strip is K(F(w)). Its increment over w->w+1 is 2 pi i k. On the other hand the actual zero factorization or the checked R45 contour formula gives increment 2 pi i m. Hence k=m. No independent peripheral-generator winding calculation for the fixed target is necessary at this stage. This does not replace the classification of an arbitrary source monodromy (D02/D03).

Rotate the source horizontally to write F(w)=w+i t+delta(w) where delta has zero mean and t is real. The holomorphic periodic mean identity (already checked StripWidth.lean) gives |t|<=epsilon=H-h. The exact R50 scalar tests verify epsilon<E=.05063. Put u=2 pi i delta and s=exp(-2 pi t). For n>=1, use any intermediate h'<h and eps'=H-h'. The nonnegative functions eps'-t-Im delta(x+i h') and eps'+t+Im delta(x-i h') have respective means eps'-t and eps'+t. The modulus of each nonzero Fourier coefficient of a nonnegative function is bounded by its mean. Apply the complex relation (C1), now to the real part of u=-2 pi Im delta+i(2 pi Re delta), without assuming its coefficients real. The two-line inversion gives
|u_n|<=4 pi[(eps'+t) exp(-2 pi n h')+(eps'-t) exp(-6 pi n h')]/(1-exp(-8 pi n h')),
and the same with t swapped for u_-n. Let h' increase to h. Since exp(-2 pi h)=R0, sum the two inequalities over n>=1 and bound 1-R0^(4n)>=1-R^4 with R=.159688>R0. Then
||u||_1 <= 8 pi E (R/(1-R)+R^3/(1-R^3))/(1-R^4)<.26=U0.
The R50 exact tests establish this last scalar comparison, sigma=1.376>exp(2 pi E), and b=.38>.208 sigma exp(U0). This argument uses no boundary extension of F to the closed strip.

## 4. Absolute convolution estimate, without a new finite-certificate premise

On the center circle put zeta=exp(2 pi i w). The periodic logarithm of f(R0 zeta)/zeta^m is, up to a constant imaginary part,
g=A0-2 m pi t+m u+sum_(j!=0) A_j s^j zeta^j exp(j u).
The sequence of coefficients of u is absolutely summable. For two absolutely summable sequences, the convolution l1 norm is <= the product of l1 norms by the triangle inequality and Tonelli on nonnegative terms. Consequently the exponential series gives ||exp(j u)-1||_1<=exp(|j| U0)-1. These series converge absolutely, allowing regrouping. Split g into its constant part, m u, the unperturbed modes A_j s^j zeta^j and the perturbation from exp(j u)-1. The perturbation l1 norm is bounded by
W0=sum_(1<=|j|<=8)|A_j| sigma^|j| (exp(|j|U0)-1)+2M b^9/(1-b) <= R51.W.
The positive-mode weighted norm of the unperturbed modes at |beta|<=R0 is bounded by
Pos0=sum_(1<=j<=8)|A_j| sigma^j R^j+M b^9/(1-b) <= R51.P.
Here M=640. The first inequalities are the analytic bounds; the last use the exact coarse boxes and exp(U0)<1.3. All terms beyond the finite cutoff are bounded by a convergent geometric series, not dropped.

Because u has zero mean, the constant coefficient obeys Re g0<=Re A0+6 pi E+W0. The remaining positive weighted coefficient sum is <=Pos0+R(3U0+W0): for j>=1, |beta|^j<=R, and the l1 error is <=3U0+W0. For the negative coefficients, use the actual zero factorization f(R0 zeta)=R0^3 H(R0 zeta) product_(i=1)^3 (zeta-alpha_i), repeated according to multiplicities. On the annulus a logarithm of f(R0 zeta)/zeta^3 equals a constant plus log H(R0 zeta)+sum_i log(1-alpha_i/zeta). The disk log term has no negative coefficients, and the usual power series for log(1-z) proves g_-j=-sum_i alpha_i^j/j. Since |alpha_i|,|beta|<=R0, the weighted negative contribution is <=3 sum_(j>=1) r0^j/j <=3r0/(1-r0).

The Poisson extension of the boundary log at an actual normalized 1-point beta therefore obeys
P(beta)<=Re A0+6 pi E+W0+Pos0+R(3U0+W0)+3r0/(1-r0)
<31/10.
The checked R51 scalar theorem is precisely this final inference once the two l1 majorizations are formalized. The actual Poisson--Jensen identity (NormalizedPoisson.lean, previously passed upstream) and the actual distance estimate (R35JensenLower.lean) give instead P(beta)>=3*(349/300)=349/100. Contradiction.

## 5. What this does and does not establish

This is a full classical chain for exclusion of the fixed oriented W=(AAAB) lift, subject to the rigor of the numerical input proof and established modular envelope. It is not a new unconditional Lean result. The important simplification is that the actual Fourier coefficient calculation does not depend on determining k or choosing a special symmetric branch, and the winding is recovered from the real source lift when needed. The formal path can now use a direct real-part coefficient identity, existing summable Fourier series convergence, then the already checked root filter and alias bounds. The source deficit, actual composition, and l1 majorization still require formalization. R56 requires the actual monodromy classification for every Configuration of (3,1), not just an assumed W lift. The final gate and all eight core obligations remain open.

Exact sources: original research/round/PROOF.md; R49_THETA_ENVELOPE.md; R55_POINT_CERTIFICATES.md; R36FourierAlias.lean, R42AliasTail.lean, R35JensenLower.lean, R51Coarse31.lean; upstream FourierHeight.lean, StripWidth.lean, NormalizedPoisson.lean. Pinned Mathlib Fourier convergence theorem as above.

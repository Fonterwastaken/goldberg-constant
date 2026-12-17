# R100 — direct quadratic G1 projection (2026-12-17)

This is a shorter sufficient analytic certificate, not a proof of the entire conjecture. The exact numerical check is independent of the old eight-step Laurent coefficient recurrence; actual applicability remains to be established in the integrated formalization.

Let r0=51/2000, R0=sqrt(r0), R=.159688, U=.76. In the actual normalized lift of R85/R92/R96 the boundary logarithm has form
g(z)=C+2u(z)+sum_{n≠0} b_n z^n exp(nu(z)), |z|=1,
where b_n=A_n exp(2πin c) includes the complex mean shift and phase. Let v(z)=sum_{|j|≤3} u_j z^j, u_0=0. R96 gives |u|,|v|≤U, |u-v|<.003. Use the same four signed shift boxes as R88, with |u_j|≤U_j and |b_n|≤B_n from its corrected arrays boxU and r88_boxA divided by 10^9. The actual target tail beyond |n|=4 is bounded by .443, and sum_{1≤|n|≤4} |n| |b_n| exp(|n|U)≤23.3 (R94). These are explicit analytic prerequisites, not new hypotheses silently assumed as facts about every configuration.

Retain T={-3,-2,-1,1,2,3} and put
P(z)=C+2v(z)+sum_{n∈T} b_n z^n(1+n v(z)+n²v(z)²/2).
Its support is contained in [-9,9], apart from the constant C.

Uniform error: first omit the target tail beyond |n|=4, and omit n=±4, costing at most .443+sum_{n=±4} B_n exp(|n|U). For retained modes |n(u-v)|≤.009<1. The standard bound |exp(x)-exp(y)|≤2|x-y|exp(|y|) when |x-y|≤1 gives the cost 2*.003*23.3; replacing 2u by 2v costs 2*.003. The absolute exponential series gives
|exp(x)-1-x-x²/2|≤exp(|x|)-1-|x|-|x|²/2.
The right side is increasing for |x|≥0, as follows directly from its nonnegative power series. Thus the remaining cost is sum_{n∈T} B_n (exp(|n|U)-1-|n|U-(|n|U)²/2).
Let eta denote the sum of these explicit upper bounds, replacing exp by the rational upper E(x)=sum_{k=0}^{12} x^k/k! + x^13/(13! (1-x/14)). The latter bound follows from term ratios ≤x/14 in the omitted series; all x≤3.04<14.

Define w(j)=j R^j for j>0 and w(j)=0 otherwise. Cauchy projection from R90 and R92 annihilates each nonpositive Laurent monomial and on positive monomials z^j gives R0 j w0^(j-1), for |w0|≤R0. This can be seen directly by differentiating z^j for j>0 and using the holomorphic inverse-coordinate split for j<0. Hence its norm on a monomial is bounded by w(j). By linearity and finite expansion, the polynomial contribution is at most
M = 2 sum_j U_j w(j)
  + sum_{n∈T} B_n w(n)
  + sum_{n∈T,j} B_n |n| U_j w(n+j)
  + (1/2) sum_{n∈T,j,k} B_n n² U_j U_k w(n+j+k).
This is just multiplication of a quadratic polynomial: no general factorial convolution or coefficient recurrence is necessary.

The error contribution is at most eta R/(1-R²) by the proved R90 Cauchy kernel average bound. The total projected norm is bounded by M+eta R/(1-R²). The exact local Fraction calculation on the extracted corrected arrays yielded the following outward rational upper bounds: .929, .645, .593, .748, for the four boxes. Each is <.94<.99. The script check_r100_quadratic.py additionally replays the live R88 DFT data and scalar bounds before performing this direct finite calculation.

Consequently, IF the actual source and target enclosures are established for every relevant actual G1 minimizer, the actual log derivative obeys r0 |H'(z)/H(z)|<.94 for |z|≤r0. This still gives the critical-point argument of R66 (1-.94>0 on the circle) and the contradiction with the stationary lower bound .99. The old .81/.8 interfaces must be generalized to this weaker threshold or replaced; do not invoke them unchanged. This route removes the eight-step convolution and large finite projection from G1 only; it does not remove G8 or the need for actual coefficient enclosures, minimizer and realized surgery. It also does not by itself establish the unconditional inequality A2>=mu.

Local verification: exact Fraction computation using the arrays extracted from current R24ShortCertificate and R88G1Table passed for all four boxes. The combined repository script with live DFT replay was added to CI but has not yet been observed to pass. No new Lean module is claimed compiled.

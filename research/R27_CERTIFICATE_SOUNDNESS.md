# R27 — proof of finite certificate soundness and shorter classical assembly

Status: mathematical derivation and new Lean source pending compilation. This does not claim that the complete modular certificates or the final theorem are kernel-verified.

## 1. Integer recurrence soundness

Let s be a finite subset of Z and u(z)=sum_{i in s} a_i z^i. For k>=0 define c_k(j)=[z^j] u^k/k!. Then c_0(j)=1_{j=0} and
c_k(j)=(1/k) sum_{i in s} a_i c_{k-1}(j-i).
For a positive integer scale S, suppose S|a_i|<=A_i, and define integers C_0(j)=S 1_{j=0},
C_k(j)=ceil(sum_{i in s} A_i C_{k-1}(j-i)/(S k)).
By induction,
S² |sum a_i c_{k-1}(j-i)| <= sum A_i C_{k-1}(j-i) <= S k C_k(j).
Dividing proves S|c_k(j)|<=C_k(j). The proof applies to arbitrary complex a_i, every degree and every index. If s is contained in [-m,m], both exact and integer recurrences vanish outside [-mk,mk] by induction. Hence for m=3 and k<=8 the entire coefficient calculation fits in [-24,24]; no spurious truncation is needed.

R27CertificateSoundness.lean implements the scaled step, the all-degree induction and the exact support statement, building on R24's kernel-checked natural-number ceilDiv_sound. The remaining formal representation lemma identifies intCoeff with the list implementation next in R24ShortCertificate. The index alignment is j = list_index-24, i = list_index-3; the support theorem justifies the zero extension used by getV. The integer recurrence proof is distinct from the numerical four-box comparisons and is valid independently of those numbers.

For the output coefficient, if S|A_n s^n|<=P_n, then
S|A_n s^n n^k c_k(j-n)| <= ceil(P_n |n|^k C_k(j-n)/S).
Summing these bounds and adding 2 C_1(j) for the 2u term gives the scaled coefficient bound. Multiplication by jR^j bounded by J_j/S and one more ceiling gives the final rounded weighted sum. This proves the arithmetic recurrence algorithm in the mathematical model; it does not by itself prove the input enclosures or the infinite-series remainder. The latter are separate from floating-point precision.

## 2. A single analytic reduction for the classical proof

Bergweiler–Eremenko, Goldberg's constants (2013), introduction and Corollary 5.1, explicitly cite Goldberg's existence theorem for an extremal function in the full class F2, and classify the extremal monodromy into five words. Since the known two-point extremal has radius mu, a strict counterexample implies a global minimizer f with radius A2<mu. After swapping f and 1-f if needed, its monodromy is one of A²B, A³B, A²BAB, A⁴B, A²BABAB (up to cyclic conjugation). Use R21B and R14D for the four other profiles, and Theorem 1.5 for the two-mark case. The global minimizer is then a G1 map, so R26's local variations preserve admissibility and invoke global minimality directly. This removes the separate G1 minimizer construction from the main classical argument and the need to reprove Corollary 5.1 for that argument. The full Lean version still needs formal counterparts of these published theorems.

## 3. Direct analytic interpretation of Jensen

For the normalized variable z and zeros alpha_i in the unit disk, set B(z)=prod_i (z-alpha_i)/(1-conj(alpha_i)z), with multiplicity. The quotient F(z)=f(R0 z)/B(z) is holomorphic and zero-free on a neighborhood of the closed unit disk (choose a slightly larger disk avoiding the poles of B and within |z|<1/R0). Removable singularities follow from equality of local orders. On the unit circle |B|=1, so log|F| is the harmonic extension of log|f(R0 z)| by uniqueness of the Dirichlet problem. At a 1-point beta, log|F(beta)|=-sum_i log rho(alpha_i,beta). Thus the Jensen comparison here can be reduced to the elementary harmonic extension theorem and finite factorization; a general meromorphic Poisson–Jensen formalization is unnecessary. The existing Laurent projection identifies its Fourier coefficients. This gives exactly the analytic lower bound used in all four non-G1 profiles, including multiplicity collisions.

## 4. Explicit alias and Taylor error contracts

If a periodic boundary function has absolutely summable complex Fourier coefficients b_l and |b_l|<=M q^|l| for l!=0, 0<q<1, then the N-point DFT on x_j=x0+j/N equals sum_{l congruent n mod N} b_l exp(2 pi i (l-n)x0). This follows by termwise summation and the finite roots-of-unity sum. For |n|<N its difference from b_n is <= M (q^(N-n)+q^(N+n))/(1-q^N) <= 2M q^(N-|n|)/(1-q^N). In particular offset x0=-1/2 causes no extra error. At n=0 this controls the mean with the same bound. These formulas require no empirical sampling assumption.

For Banach algebra exponential, ||exp(X)-exp(Y)|| <= ||X-Y|| exp(max(||X||,||Y||)) in the commutative algebra, by integrating exp((1-t)Y+tX)(X-Y). For ||X||<=a<K+2, the remainder after degree K is <= a^(K+1)/((K+1)! (1-a/(K+2))). These universal estimates justify the tails in R24C when the coefficient envelopes have been established. They can be used as reusable analytic theorems instead of re-proving a separate error formula for each box.

## 5. Remaining gates

The proof candidate still requires a genuine Lean bridge to the modular covering and logarithm, verified coefficient generation (not a hardcoded enclosure assumption), convergence/series and differentiation soundness, the harmonic cutoff on the actual two-point constant, local variation/minimality and the unconditional final theorem. R27 neither supplies these in full nor establishes independent review or scientific priority. The final gate remains unchanged.

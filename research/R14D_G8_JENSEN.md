# R14D — exclusion of the (3,2) profile by modular Fourier coefficients and Poisson–Jensen

Research proof candidate, not independently refereed and not a complete Lean formalization. No priority claim. This argument bypasses the proposed G8 moduli/Clark search; it does not prove a uniform Clark deficit.

## Theorem
There is no holomorphic f on the unit disk with exactly three zeros and two 1-points, counted with multiplicity, all of modulus at most r=51/2000. The infimum of enclosing radii for this profile is strictly greater than r. Interchanging labels by f -> 1-f is allowed. No assumption of simple points or extremality is needed.

## 1. Monodromy
Use modular lambda uniformization of C minus {0,1}, with positive peripheral generators A=[[1,2],[0,1]], B=[[1,0],[-2,1]] in Gamma(2)/{±I}. On the annulus r<|z|<1 the image has winding numbers (3,2). Its monodromy is nonperipheral, since powers of the three peripheral loops have abelianizations (k,0),(0,k),(k,k) up to sign. By Bergweiler–Eremenko, Goldberg's constants, Theorem 3.1 (arXiv:1111.2296), its absolute trace is at least twice its cyclically reduced word length, hence >=10. The trace is 2 modulo 4 up to sign (determinant one, odd diagonal, even off-diagonal). Extend radial slits from zero through the marked points to radius r, adding rays if necessary to give five rays. Dubinin's slit modulus inequality as used in the proof of BE Theorem 1.3 gives 2 pi mod >= log(1/r)+(2/5)log(1+sqrt(1-r^10)). The slit annulus lifts to the target cyclic cover of width pi/L, L=2 acosh(|trace|/2). Its modulus cannot exceed pi/L: in normalized periodic strip coordinates the lift has degree one, so the mean imaginary part on each horizontal line is its height plus a constant. If |trace|>=14, the upper bound 2 pi^2/L is <3.76 while the lower bound is >3.932 (check_jensen.py). Thus |trace|=10 and word length=5. Abelianization forces all five letters positive, so up to cyclic permutation the word is A^3 B^2 or A^2 B A B. Their traces are -22 and 10 respectively. Hence W=A^2 B A B=[[13,-10],[4,-3]], L=2 acosh(5).

## 2. Target periodic function and certified coefficients
Put a=sqrt(3/2), T(w)=2+a(i exp(Lw)-1)/(1+i exp(Lw)). This maps |Im w|<pi/(2L) conformally to the upper half-plane, with T(w+1)=W T(w). Define H(w)=log(lambda(T(w)))-6 pi i w, using the logarithm branch real at w=0. It is periodic because winding about 0 is three. The identity T(-conj w)=4-conj T(w) and modular lambda symmetry give H(-conj w)=conj H(w), hence its Fourier coefficients A_n are real.

For |y|<=1/4 reduce x modulo 1 to [-1/2,1/2]. Im T=2a cos(Ly)/(exp(Lx)+exp(-Lx)-2 sin(Ly)). Since exp(L/2)+exp(-L/2)=10, the bounds 0.067<Im T<16 follow. With q=exp(pi i T), |q|<0.82. The standard product lambda=16q product_{j>=1}[(1+q^(2j))/(1+q^(2j-1))]^8 gives |Re H|<=log16+16pi+8*.82/(1-.82)^2+3pi/2<300. Write B_n(y) for the real Fourier coefficient of Re H on the line y. For n>0,
B_n(y)=(A_n exp(-2pi n y)+A_{-n} exp(2pi n y))/2.
Solve at y=±1/4 to obtain |A_{±n}|<=600 exp(-pi n/2)/(1-exp(-pi n))<640*.208^n.

At y=±1/20, Im T>.194 and |q|<.56. Use the first 100 terms of log|lambda|=log16-pi Im T+8 sum_{j>=1}(-1)^j log|1+q^j|. Absolute tail <=8*.56^101/((1-.56)(1-.56^101))<10^-22. Evaluate at x=i/128-1/2, i=0,...,127; cosine discrete Fourier transforms give enclosures for B_n, n<=16. Re H differs from log|lambda| by the constant 6pi y, irrelevant for n>0 and canceled when averaging the two means for A_0. The coefficient envelope on these lines is 640*.29^|n| for n!=0. Aliasing error <=2*640*.29^(128-16)/(1-.29^128)<10^-45. Solve the two equations to get enclosures of A_n for |n|<=16. All elementary evaluations and inequalities are checked by cert_modular_exact.py using integer intervals of scale 10^42 and explicit Taylor remainders. See modular_coefficients.json.

## 3. Source periodic lift
Put R0=sqrt(r), z_original=R0 exp(2pi i w), h_s=log(1/r)/(4pi), h_t=pi/(2L). The map on the original round annulus lifts to F:|Im w|<h_s -> |Im F|<h_t with F(w+1)=F(w)+1. Rotate the source variable so the real part of the mean of F(w)-w vanishes. Then F=w+it+delta(w), |t|<=epsilon=h_t-h_s< E=.05063. Put s=exp(-2pi t), z=exp(2pi i w), u(z)=2pi i delta(w)=sum_{n!=0} u_n z^n. On lines y=±h'<h_s the nonnegative harmonic deficits h_t-Im F(x+ih') and h_t+Im F(x-ih') have means h_t-h'∓t, so each nonconstant Fourier coefficient has magnitude at most its mean. Solve their two equations for the coefficients of delta, then let h' increase to h_s. For n>=1 this gives
|u_n| <=4pi[(epsilon+t)R0^n+(epsilon-t)R0^(3n)]/(1-R0^(4n)),
|u_-n|<=4pi[(epsilon-t)R0^n+(epsilon+t)R0^(3n)]/(1-R0^(4n)).
Summing the two bounds gives the Wiener norm ||u||_1<.26; max(s,1/s)<1.376. These constants are certified in check_jensen.py. The periodic logarithm of f(R0 z)/z^3 has Laurent series g, with

g(z)=A_0-6pi t+3u(z)+sum_{n!=0} A_n s^n z^n exp(nu(z)).

Its real part on the unit circle equals log|f(R0 z)|. The identity follows by composing H with F. Additive imaginary constants from branch choices do not affect the argument.

## 4. Jensen lower bound and moment cancellation
The three normalized zeros alpha_i satisfy |alpha_i|<=R0, with multiplicity. On |z|<1/R0, f(R0 z)=product_i(z-alpha_i) exp(h(z)) with h analytic. Expanding the factors on |z|=1 gives g_-n=-sum_i alpha_i^n/n, so |g_-n|<=3R0^n/n. For a normalized 1-point beta, |beta|<=R0, the Poisson extension of the boundary logarithm is
P(beta)=Re g_0+Re sum_{j>=1}(g_j+conj(g_-j)) beta^j.
Poisson–Jensen gives P(beta)=-sum_i log |(beta-alpha_i)/(1-conj(alpha_i) beta)|. The pseudohyperbolic distance between two points of modulus <=R0 is <=2R0/(1+R0^2) (square the formula and maximize over angle and radii). Consequently P(beta)>=3 log((1+r)/(2R0))>3.49, certified by a rational exponential comparison.

For the upper bound set c=A_1 s/3, K=g_0-c g_-1. Then Re g_0<=Re K+3R0 |c|. At u=0, K=A_0-6pi t-A_1 A_-1/3. In the kth Taylor term define D_{n,k}=n^k A_n for n!=0, D_{0,1}=3, D_{0,k}=0 for k>1. The contribution to K is
sum_n s^n [D_{n,k}-(A_1/3)D_{n-1,k}] [z^-n](u^k/k!).
In particular the coefficient n=1,k=1 vanishes exactly. This cancellation is essential; combining before taking absolute values retains it.

## 5. Uniform rational certificate (all parameters, not sampling)
Truncate |n|<=16 in target Fourier series, |n|<=12 in u, Taylor degrees k<=16. Let R=.159688>R0, sigma=1.376, U=.26, q=.208, b=.38>q sigma exp(U). The omitted target-mode l1 norm is <=2*640*b^17/(1-b). The omitted u norm is <=4pi(2E)/(1-R^4)[R^13/(1-R)+R^39/(1-R^3)]; the resulting composition error is at most that times (3+2*640*b/(1-b)^2), by the integral exponential difference bound. For truncated modes the Taylor remainder is at most sum_{1<=|n|<=16}|A_n| sigma^|n| (|n|U)^17/(17! (1-|n|U/18)). Sum these three errors and round upward to obtain e<.001 (the actual bound is approximately .000148383795462). The truncated g has l1 norm <1000. Thus the positive weighted tail j>12 is <=1000 R^13; the truncation error contributes <=R e to the positive weighted sum and <=(1+|c|)e to K. Negative weighted coefficients of the full g contribute <=3r/(1-r).

Partition the entire closed interval [-E,E] into 64 closed equal subintervals. On each, compute rational enclosures for s^n and upper bounds on every |u_n| by replacing epsilon by E and t by the appropriate endpoints in the inequalities of section 3. Convolution of the nonnegative Laurent coefficient bounds, with upward rounding at scale 10^22 at each multiplication/division by k, bounds every coefficient of u^k/k!. Evaluate the expression for K with interval coefficient differences before absolute values, add 3R|c| and its error bound. Evaluate the positive weighted coefficients through j=12 by the same convolution and triangle inequality, add their tail and error and the negative bound. This is precisely check_jensen.py. Its exact rational assertions establish P(beta)<3.45 on all 64 intervals; the largest upper bound rounded upward to 10^-6 is 3.385545. This contradicts section 4. The proof does not use a minimizer, a Clark bound, a critical-point assumption, or uniformization of a variable five-puncture surface.

## 6. Strict infimum
If an infimum <=r were approached by admissible maps, choose a fixed larger radius r1<1 containing their marked points. Montel on r1<|z|<1 gives a subsequential spherical limit. A constant limit other than 0,1,infinity forces both winding numbers zero on an intermediate circle; limit 0 or 1 forces the other winding number zero; limit infinity forces equal winding numbers by Rouche. A nonconstant meromorphic limit has no poles there, since uniform boundedness on a small surrounding circle gives boundedness inside by the maximum principle. Convergence on intermediate circles then extends to locally uniform holomorphic convergence in the entire disk by the maximum principle for differences. Rouche preserves the two multiplicities, and Hurwitz excludes marks outside the limiting radius. This produces the impossible map at radius <=r. Hence the infimum is strictly >51/2000.

## Reproduction and scope
Extract research/g8-jensen-certificate.zip (SHA-256 e0b47f0ee6e300f5256ce2325f9973fea5026b179c3caaae479900e294910b12). Run python3 cert_modular_exact.py followed by python3 check_jensen.py (standard library only). Neither script checks the classical analytic theorems themselves. The modular product, slit modulus and trace bounds are external classical inputs; the composition and Jensen inequalities above are mathematical proofs requiring independent audit. This closes G8 in this proof candidate, not G1 or the full Goldberg conjecture. The earlier G1/G8 reduction is a separate analytic result.

Reference: W. Bergweiler and A. Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), arXiv:1111.2296, Theorems 1.3 and 3.1 and proof of 1.3; classical modular lambda product and Poisson–Jensen formula.

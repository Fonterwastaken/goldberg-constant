# R66 — Goldberg A₂ = μ: integrated classical proof candidate

**Status, 16 December 2026.** This is a consolidated candidate argument for the original A₂ conjecture, not a certified solution or a priority claim. All numerical constants below refer to exact rational inequalities, not floating-point guesses. Classical analytic steps are derived here or in the explicitly linked supporting proofs. Independent mathematical review and a single unconditional Lean theorem remain required by the project's release gate.

## 1. Original problem, existence and exact cutoff

Let D be the unit disk. The admissible class consists of holomorphic f on D with finitely many zeros and 1-points, both nonempty, of unequal total multiplicities m,n. The radius r(f) is the maximum modulus of the marked points. A₂ is the infimum of r(f). The two-point extremal constant μ is the minimum over the subclass with exactly two distinct marked points. We use Bergweiler–Eremenko (BE), *Goldberg's constants*, J. Anal. Math. 119 (2013), arXiv:1111.2296, Theorems 1.4–1.5, for the two-point extremal and lower bound in that subclass. Thus A₂≤μ. The existence of an A₂ extremal is Goldberg's theorem recalled in their introduction.

Set r₀=51/2000. The strict comparison μ<r₀ does not rely on the approximate decimal value in BE. Their conformal representation (7.3), (7.5), (8.3), (8.4) gives μ=tan(π(1-H(0))/4), with H the sum of harmonic measures of the two removed tangent circles in Q₃. The explicit bounded harmonic subsolution W in [MU_CUTOFF.md](MU_CUTOFF.md) has W≤0 on the outer circle and W≤1 on the two inner circles, with exceptions only at the two tangencies. For clarity, write u=(1-z)/(√2(1+z)), v=1/(2u), and F_b(u)=1/(b-u)-1/(b+u). Then W=Re[λ(u+v)+Σ c_j(F_bj(u)+F_bj(v))], with λ=.915719, b=(7/4,2,5/2), c=(.032008,-.366488,-.135403). On Q₃, 0<Re u,Re v<1. The inner circle boundary rational function has nonnegative numerator for 1-W: check_mu.py verifies the Bernstein coefficients on [0,1] and the translated power coefficients on [1,∞). The maximum principle applied to W-H+ε log(|z-1||z+1|/4) and ε↓0 gives H≥W. Its value at zero is >.96757, and

π(1-H(0))/4 < (22/7)(1-.96757)/4 < r₀-r₀³/3 ≤ arctan r₀.

Consequently μ<r₀. All scalar comparisons are verified by check_mu.py.

Suppose A₂<μ and take an A₂ extremal f, r=r(f)<r₀. Replace f by 1-f if necessary so m>n. No assumption of simple marks has yet been made. Alternatively, compactness within the simple (2,1) profile can be proved by the Montel/Rouché argument in R17_PROOF.md §5: unequal winding rules out every constant limit, local maximum modulus rules out poles on the annulus, convergence extends inside, and Rouché preserves multiplicities. A collision reducing the marked set to two points would violate the two-point lower bound.

## 2. Global monodromy and the geometric exclusions

For any f with r(f)≤r₀, let q be the number of distinct marks and N=m+n. An outer loop in the punctured disk has image of winding (m,n) by the argument principle. In the modular covering λ:H→C\{0,1}, its deck word W is nonperipheral: the peripheral powers have winding (k,0), (0,k), or (k,k), up to signs. The free positive peripheral generators are A=[[1,2],[0,1]], B=[[1,0],[-2,1]], acting projectively. The corresponding hyperbolic translation length is L=2 acosh(|tr W|/2).

Any annulus in the outer class lifts through f to the target cyclic covering, and in period-one strip coordinates the lifted map F satisfies F(w+1)=F(w)+1. The imaginary mean of F(w)-w along any horizontal period is constant by holomorphicity and periodicity. The target strip therefore cannot have smaller width than the source. Its width is π/L, so 2π mod(A)≤2π²/L. Apply this first to the actual round annulus r₀<|z|<1. If |tr W|≥18, then L≥2 acosh(9)>28/5. Hence

log(1/r₀)=2π mod(A)<1210/343<183/50<log(1/r₀),

a contradiction. The trace of a Γ(2) matrix of determinant one is 2 mod 4 (odd diagonal entries whose product is 1 mod 4). BE Theorems 1.2 and 3.1 give |tr W|≥2N* with N*=N for odd N and 2N-3 for even N, by applying the word trace bounds to the cyclic reduced representative whose length is at least N and congruent to N mod 2. Thus |tr W|≤14 implies N≤7, with N=6 excluded.

For q radial slits from zero to r₀ containing all marks (add rays when directions coincide), Dubinin's slit estimate as used in BE proof of Theorem 1.3, equation preceding (5.2), gives

2π mod(A_slit) ≥ log(1/r₀)+(2/q)log(1+√(1-r₀^(2q))).

Since q≤N≤7, this exceeds 183/50+(2/7)(17/25)=1349/350. If |tr W|≥14 then L≥2 acosh(7)>263/50 and 2π mod(A_slit)<48400/12887<1349/350. All exact scalar inequalities in these two arguments are checked by check_r66_trace.py. Thus only traces 6 and 10 remain; the published BE trace result for (4,1) rules out that profile, and N=7 is excluded by the trace bound. With m>n≥1 the only remaining profiles are (2,1),(3,1),(3,2).

Here is the finite-core argument removing (3,1) and nonsimple (3,2) (full details in R56_FINITE_CORE_ALTERNATIVE.md). X=D minus the q marks has an outer simple geodesic of length ℓ, finite core C of area 2π(q-1) by Gauss–Bonnet, and an outer funnel. By Schwarz–Pick and the target word trace bound, ℓ≥2 acosh(5) for (3,1),(3,2). Lift the inclusion of the slit annulus injectively to the cyclic cover Y associated with the outer geodesic. In Fermi coordinates x mod 1,u real, its metric is du²+ℓ²cosh²u dx². Set v=atan(sinh u)/ℓ. This gives a flat conformal cylinder with |v|<π/(2ℓ), hyperbolic area density ℓ² sec²(ℓ v). The positive half maps isometrically onto the funnel.

Write S for the lifted slit annulus. Its conformal parametrization by a flat cylinder of circumference one has each horizontal image winding once. Cauchy–Schwarz and integration give mod(A_slit)≤flat area(S). On S over the funnel, the upstairs distance |u| to the axis is at least the projected distance to the geodesic, since the covering is a local isometry. Using injectivity on S, integrate the ratio of flat to hyperbolic area over the funnel; the bound is π/(2ℓ). This accounts even for negative-half points projecting to the funnel. Over C the lift lies in the negative half. If its flat area is b, its hyperbolic area is at least that of -b<v<0 (exchange equal flat-area parts using monotonicity of the density), namely ℓ tan(ℓ b). As the projected area is ≤2π(q-1),

mod(A_slit) ≤ [π/2+atan(2π(q-1)/ℓ)]/ℓ.

For q≤4 this implies 2π mod(A_slit)<17537209302589/4399080840000<4, using π<22/7, ℓ>229/50 and atan x≥x-x³/3 for x≥0 (check_r56_finite_core.py). But the slit estimate is >183/50+(1/2)(17/25)=4. Thus (3,1) and every (3,2) with a collision are excluded. The two-point theorem excludes the double-zero (2,1) case below μ.

The only candidate counterexamples are now G1=(2,1,three distinct marks) and G8=(3,2,five distinct marks).

## 3. Actual target axes, not freely specified Fourier series

For (2,1) the cyclic word length is odd and ≤5. At length 3 its word is cyclically AAB. At length 5 an extra A and A⁻¹ cannot occur with only one B in a cyclically reduced word; the remaining possibility is a cyclic rotation of AB⁻¹ABB, whose trace is -38. Thus the representative in PSL is W21=[[7,-4],[2,-1]]. For (3,2), length is exactly 5 and all letters positive. Up to cyclic rotation there are A³B² (absolute trace 22) and A²BAB (absolute trace 10). Thus W32=[[13,-10],[4,-3]]. These trace calculations can also be performed by multiplying the two displayed integer matrices.

For both cases put c=2 and let (k,a,b) be (3,√2,2) or (5,√(3/2),4), respectively. Define

L=2 log(k+√(k²-1)), H=π/(2L), T(w)=c+a(i exp(Lw)-1)/(1+i exp(Lw)).

The exponential i exp(Lw) maps |Im w|<H conformally onto the upper half-plane; the real fractional linear map following it is an automorphism there. Since k²-b²a²=1 and exp L=(k+ba)², direct substitution gives T(w+1)=W T(w), with W=[[k+bc,-b(c²-a²)],[b,k-bc]]. This is exactly W21 or W32. Also T(-conj w)=2c-conj T(w).

Let P(w)=λ(T(w)), nonzero and holomorphic on the strip. Take a holomorphic logarithm K there; K(w+1)-K(w)=2πi m₀ for an integer m₀. The function h=K-2πi m₀ w is periodic. Its Laurent series in ζ=exp(2πi w) is Σ A_n ζ^n on the corresponding annulus, with actual coefficients from Cauchy's integral formula. The real function U_targ(w)=log|P(w)| is periodic and even in x=Re w by the reflection identity for T and λ (real q-series coefficients and λ(τ+2)=λ(τ)). Write B_n(y)=∫₀¹ U_targ(x+iy)exp(-2πinx) dx. For n≠0,

2 B_n(y)=A_n exp(-2πny)+conj(A_-n)exp(2πny).

The linear term 2πm₀y affects only n=0. Evenness and reality make B_n real. Solving this equation at ±Y with Y>0 proves that A_n and A_-n are real for n>0, without choosing a special phase for K. Explicitly, with E_n=exp(2πnY),

A_n=2(E_n B_n(-Y)-B_n(Y)/E_n)/(E_n²-E_n⁻²),

and A_-n is obtained by swapping the two heights. Re A₀ is the average of B₀ at the two heights. Only Re A₀ will be used.

### Actual global envelope and alias error

In a standard modular fundamental domain, |q|=|exp(πiτ)|≤1/14. For normalized theta series S₂=Σ_{j≥0}q^{j(j+1)}, S₃=1+2Σ_{j≥1}q^{j²}, one has |S₂-1|≤1/195 and |S₃(±q)-1|≤2/13 by geometric sums. The identities λ=16q S₂⁴/S₃⁴ and 1-λ=S₃(-q)⁴/S₃(q)⁴ imply 8|q|≤|λ|≤32|q| and 1/4≤|1-λ|≤4. The six cross-ratio transforms therefore have modulus in [|q|/128,128/|q|]. Reduction to the fundamental domain and Im(γτ)=Im τ/|c'τ+d'|²≤max(Im τ,1/Im τ) (integer bottom row of determinant-one γ) give globally

|log|λ(τ)|| ≤ π max(Im τ,1/Im τ)+log128.

For |x|≤1/2 the exact imaginary-part identity is

Im T(x+iy)=2a cos(Ly)/(exp(Lx)+exp(-Lx)-2 sin(Ly)).

Use Yenv=2/5 for (2,1), Yenv=1/4 for (3,2). The denominator is ≤2k+2 and ≥2-2 sin(L Yenv); the numerator is between 2a cos(L Yenv) and 2a. Both heights are within H. The interval checks in check_r65_g1_boxes.py and check_r65_g8_boxes.py yield respectively .055<Im T<120 and .067<Im T<16, hence |B_n(±Yenv)|≤700 and ≤300. Solving the two-height identity above yields

|A_±n| ≤ M q₀^n, n≥1,

with (M,q₀)=(1500,.082) and (640,.208), respectively. On the sampling heights ±Y, Y=1/20, it follows that |B_n|≤M q_a^|n| for n≠0 with q_a=.113,.29. The corresponding Fourier series are absolutely convergent (equivalently, use the actual Laurent series above). At N=32, discrete averaging against exp(-2πinx) equals the sum of B_{n+ℓN} over integers ℓ by the geometric root-of-unity filter. For |n|≤K=16 the omitted terms have absolute sum ≤2M q_a^(N-K)/(1-q_a^N), including the alias at Nyquist n=16. The exact evenness reduces each 32-point DFT to 17 cosine terms with endpoint weights one and other weights two. This explains every alias inflation and every DFT input in R65.

### Actual point boxes

The code round/r65_point_boxes.py evaluates the actual axis and q at these 68 points. It checks Im T>9/40 and |q|<1/2. For the six-term truncations of S₂ and S₃ the geometric tails are bounded by 2^-56/(1-2^-16) and 2·2^-49/(1-2^-15). Both truncated norms are <3. Squaring changes the norms by <10^-13, as checked by exact rational comparisons. Thus the interval enclosure of log16-π Im T+2log|S₂|²-2log|S₃|² is valid for log|P|; the lower endpoints for both logarithm arguments are checked positive. All table endpoints are outward rational bounds, not estimates of unknown coefficients.

The fixed-point interval primitives in round/cert_extra.py use outward integer rounding, explicit convergent Taylor/remainder bounds for exp, log, sin and cos, rational square-root bounds, and an alternating arctangent certificate for π. This arithmetic and its connection to the stated functions require review; they are not Lean axioms. The two R65 scripts enclose B_n by the half-grid DFT with the proved alias error, invert the height system, and intersect with the global magnitude bound. This provides enclosures for the *actual* A_n for |n|≤16, not arbitrary supplied Fourier data.

## 4. Every actual source lift obeys the certificate hypotheses

Write R₀=√r₀ and h_s=log(1/r₀)/(4π). The round annulus r₀<|z|<1 is parametrized by z=R₀ exp(2πiw), |Im w|<h_s. The composition with f lifts holomorphically to the universal modular cover on this simply connected strip. Conjugate the lift by an element of Γ(2) so its period deck element is W as classified above. Composing with T⁻¹ gives F into |Im w|<H with F(w+1)=F(w)+1 and f(z)=P(F(w)). The increment of K(F(w)) is 2πi m₀; by the argument principle for f on the circle, m₀=m. This obtains the winding in the target formula from the actual source, without assuming it separately.

The mean of F(w)-w is constant along horizontal periods. Rotate the source (replace f(z) by f(e^{2πiα}z)) to eliminate its real mean. Thus F=w+it+δ(w), with t real and periodic δ of mean zero. Averaging the strip inequality gives |t|≤ε=H-h_s. Let u=2πiδ, s=exp(-2πt). At heights ±h', 0<h'<h_s, the two nonnegative deficits H-Im F(x+ih') and H+Im F(x-ih') have means H-h'∓t. A Fourier coefficient of a nonnegative function has modulus at most its mean. Apply the actual two-height identity for the complex Laurent coefficients of u to Re u=-2π Im δ (the opposite coefficient is conjugated), and solve the two linear equations. Taking h'↑h_s is legitimate for the inequalities at each fixed n and does not assume boundary continuity. This gives, for n≥1,

|u_n| ≤ 4π[(ε+t)R₀^n+(ε-t)R₀^(3n)]/(1-R₀^(4n)),
|u_-n| ≤ 4π[(ε-t)R₀^n+(ε+t)R₀^(3n)]/(1-R₀^(4n)).

Use R=.159688>R₀, and the constants in the following table (all decimals exact rational):

| profile | E≥ε | U | σ | b₀ | M | q₀ |
|---|---:|---:|---:|---:|---:|---:|
| G1 | .15359 | .76 | 2.63 | .47 | 1500 | .082 |
| G8 | .05063 | .26 | 1.376 | .38 | 640 | .208 |

Summation proves ||u||₁<U; s and 1/s are <σ; q₀σ exp(U)<b₀. These scalar checks are included in both scripts. Truncating u to |n|≤N_U gives uniform error at most

U_tail=8πE/(1-R⁴)[R^(N_U+1)/(1-R)+R^(3(N_U+1))/(1-R³)].

In fact the same bound holds in the absolute Laurent coefficient norm. Composing the actual logarithm with F gives the Laurent logarithm g of f(R₀ζ)/ζ^m:

g=A₀-2πmt+mu+Σ_{n≠0} A_n s^n ζ^n exp(nu).

Here equality of logarithms is up to an irrelevant imaginary constant. Since f has exactly m zeros counted with multiplicity, f(z)=H_f(z)Π(z-a_i) with H_f holomorphic and zero-free on D. Choose a holomorphic logarithm of H_f. On the unit ζ circle,

g_-j= -Σ_i (a_i/R₀)^j/j, j≥1,

and g_j for j≥1 is exactly the j-th Taylor coefficient of log H_f(R₀ζ). This follows by expanding log(1-a_i/(R₀ζ)); all |a_i|≤r₀<R₀. There is no artificial moment assumption.

## 5. Soundness of the uniform finite projection

Use truncations N_A,N_U,N_K, and keep only positive output indices j≤N_P explicitly. Let u_tr be the truncated u, and let p be the finite Laurent polynomial obtained from g by retaining A₀-2πmt, m u_tr and target modes 0<|n|≤N_A, replacing exp(nu) by Σ_{k=0}^{N_K}(n u_tr)^k/k!. Write W_n=|A_n|σ^|n|exp(|n|U), bounded by the certified coefficient intervals. Let K=16. Then the supremum of |g-p| on the circle is at most η=E_A+E_U+E_K, where

E_A=Σ_{N_A<|n|≤K}W_n+2M b₀^(K+1)/(1-b₀),

E_U=U_tail[m+Σ_{1≤|n|≤K}|n|W_n+2M b₀^(K+1)(K+1-Kb₀)/(1-b₀)²],

E_K=Σ_{1≤|n|≤N_A}|A_n|σ^|n| (|n|U)^(N_K+1)/[(N_K+1)!(1-|n|U/(N_K+2))].

The first is the geometric bound for omitted target terms; the second uses exp(nu)-exp(nu_tr)=n(u-u_tr)∫₀¹exp(n[(1-v)u_tr+vu])dv; the third sums the Taylor remainder by the successive-term ratio. Both |u|,|u_tr|≤U, and the denominators are positive for the selected cutoffs. The nonconstant-base part p-(A₀-2πmt) has supremum bounded by P_poly=mU+Σ_{1≤|n|≤K}W_n. All its nonzero Laurent coefficients have modulus ≤P_poly by the coefficient integral. This is the poly bound in the scripts.

For e=g-p, normalized integration and finite orthogonality give Σ_{j∈J}|e_j|²≤η² for every finite set of signed indices. Thus for any nonnegative square-summable weights w_j,

Σ w_j|e_j| ≤ η (Σ w_j²)^(1/2),

by Cauchy–Schwarz on finite sets and passage to the increasing limit. This is an actual Bessel estimate, independent of whether the errors have small absolute Laurent norm.

The recurrence used in the scripts bounds every coefficient of u_tr^k/k!, not point samples of u. On each of four closed t intervals partitioning [-E,E], use the endpoint bounds in §4 and a rational interval for s. Let S be the integer scale, U_n the upward rounded S times the upper bound for |u_n|. Set V₀(0)=S and V₀(j)=0 otherwise; then

V_k(j)=ceil(Σ_n U_n V_{k-1}(j-n)/(S k)).

Induction by polynomial multiplication gives |[ζ^j]u_tr^k/k!|≤V_k(j)/S. Outside the finite support the coefficient is zero. Multiplying by the appropriate upward rounded target weights and summing proves the finite projections in the scripts (every rounding is upward on a nonnegative summand). In G8 signed interval subtraction is performed *before* taking the absolute upper bound, as detailed next. This supplies the analytic justification of the numerical recurrence, rather than assuming a relation between its arrays and the actual source.

## 6. G8: apply Poisson–Jensen at the actual 1-point

For an actual normalized 1-point β=z_1/R₀, |β|≤R₀, the harmonic extension of Re g on the unit circle is

J(β)=Re g₀+Re Σ_{j≥1}(g_j+conj(g_-j))β^j.

Poisson–Jensen (or factoring out the Blaschke factors for α_i=a_i/R₀) gives

J(β)=Σ_{i=1}^3 log |(1-conj(α_i)β)/(β-α_i)|,

because f(R₀β)=1 and |ζ|=1 on the boundary. All zeros are counted with multiplicity, and β differs from every α_i. The pseudohyperbolic distance between points of modulus ≤R₀ is at most 2R₀/(1+R₀²): maximize the squared ratio first over the angle (its numerator and denominator differ by a positive constant), then use monotonicity of (s+t)/(1+st) in s,t≥0 below one. Consequently

J(β)≥3 log((1+r₀)/(2R₀))>349/100.

The final strict inequality is checked in the G8 script with R>R₀.

Now put c₁=A₁s/3 and K(g)=g₀-c₁g_-1. Since |g_-1|≤3R₀, Re g₀≤Re K(g)+3R₀|c₁|. For the polynomial p the base constant of K(p) is A₀-6πt-A₁A_-1/3. Put D(n,k)=n^k A_n for retained nonzero n, D(0,1)=3, D(0,k)=0 otherwise, and D=0 outside the retained target support. The k≥1 contribution to K(p) is exactly

Σ_n s^n [D(n,k)-(A₁/3)D(n-1,k)] [ζ^-n]u_tr^k/k!.

This identity includes the shifted endpoint n=N_A+1. It is the signed cancellation evaluated by the interval Kabs in the code, before absolute values. No upper bound on unknown phases of the source coefficients has been silently substituted for this cancellation.

The joint error from K(e) and the positive projection is ≤η sqrt(1/(1-R²)+|c₁|²) by §5 applied to indices -1,0,1,... with weights |c₁|,1,R,R²,... . The negative contribution from g itself, not its polynomial approximation, is ≤3Σ_{j≥1}r₀^j/j≤3[r₀+r₀²/(2(1-r₀))]. The positive polynomial tail after N_P is ≤P_poly R^(N_P+1)/(1-R). Together with the finite base and recurrence terms these are exactly the cap and accumulation in round/check_r65_g8_boxes.py. Use (N_A,N_U,N_K,N_P)=(10,6,10,8), S=10^12. The integer upper bounds on the four closed t intervals are

3488124040778, 2879427570239, 2347962047386, 1889303405122.

Thus J(β)≤3.488124040778<3.49, contradicting the actual Jensen lower bound. This is a classical G8 exclusion argument using the exact arithmetic certificate, not a kernel-checked G8 theorem.

## 7. G1: actual derivative bound and unmarked critical point

For (2,1) use the positive coefficients identified in §4. On |z|≤r₀,

r₀|H_f'(z)/H_f(z)|≤Σ_{j≥1}j |g_j|R₀^j.

The constant base term has no effect. With e=g-p, the weighted error is ≤η sqrt(R²(1+R²)/(1-R²)³)<.17η by §5, using the differentiated geometric series. The positive polynomial tail is ≤P_poly R^(N_P+1)(N_P+1-N_P R)/(1-R)². These and the finite coefficients are precisely the weighted term and recurrence in round/check_r65_g1_boxes.py. Use (N_A,N_U,N_K,N_P)=(4,3,8,6), S=10^9. The four exact upper integer outputs are

795310688, 573922228, 519202211, 631238996.

Consequently the uniform bound for the actual zero-free factor is r₀|H_f'/H_f|<4/5. The R65 error allowance is used here, not the smaller allowance from a different R55 certificate.

At the remaining simple (2,1) extremal, write f=(z-a)(z-b)H_f. Choose r<ρ<r₀. On |z|=ρ,

Re(zf'/f)=Re[z/(z-a)+z/(z-b)+zH_f'/H_f]>1-4/5>0.

The first two real parts exceed 1/2 since |a|,|b|<ρ. The argument principle applied to this right-half-plane-valued boundary function yields wind(f')=wind(f)-wind(z)=1. Thus there is a critical point d with |d|<ρ, and it is not one of the three simple marked points.

## 8. Realized variation of the actual minimizer

Here t is a new real variation parameter, distinct from the strip translation. Choose a small disk around d containing no other critical point and no mark, and a smooth real cutoff χ equal to one near d, vanishing outside it. Let P=c/(z-d), c arbitrary complex, and g_t=f+tχ f'P. The singularity at d is removable. For small t the compact perturbation creates no zeros or 1-points because |f| and |f-1| have positive minima on its compact support. Outside the transition annulus g_t is holomorphic; on that annulus f' is bounded away from zero. Its Beltrami coefficient is therefore μ_t=t A+O(t²) in L∞ and L^p, with A=∂bar(χP) on the transition and zero elsewhere. Its support is away from zero even when d=0.

Reflect μ_t across S¹ with J(z)=1/conj z using ν_t(z)=(z/conj z)² conj μ_t(Jz) outside, and μ_t inside. The support stays in a fixed compact subset of the plane. The principal quasiconformal solution ψ_t=z+C(k_t) satisfies k_t=(I-ν_t B)^-1 ν_t, where C is the Cauchy transform and B the Beurling transform. Fix p>2. B is bounded on L^p; the Neumann expansion for sufficiently small |t| gives k_t=t A# + O(t²) in L^p, with fixed compact support. The Cauchy kernel bound by Hölder (locally |z|^-1 in L^{p/(p-1)}), with compact support, gives ψ_t=z+t C(A#)+O(t²) uniformly. Normalize by η_t=(ψ_t-ψ_t(0))/(ψ_t(1)-ψ_t(0)); it fixes 0,1,∞ and commutes with J by uniqueness of the normalized Beltrami solution, hence maps D onto D.

The exact derivative can be exhibited without any assumed infinitesimal motion of marks. Define

V=(χ-1)P+conj(c) z³/(1-z conj(d)).

It is smooth on the closed disk, ∂bar V=A, and tangent on the circle since V=-z²conj V there. Add a disk-automorphism generator W=a-conj(a)z²+ibz to get N=V+W with N(0)=N(1)=0 (take a=-V(0) and b=-Im(V(1)+a-conj(a))). Extend N outside by -z²conj N(Jz); the two formulas are holomorphic near S¹ and agree there, hence agree on their overlapping annuli. The extended field E is smooth, ∂bar E=A#. As N(z)=b₁z+b₂z²+O(z³) near zero, E(z)=-conj(b₁)z-conj(b₂)+O(1/z) at infinity. Cauchy–Pompeiu applied to E+conj(b₁)z+conj(b₂) proves it equals C(A#). Substituting at zero and one shows exactly

(d/dt)η_t|₀=N.

Postcompose η_t with disk automorphisms having generator W₀-W, for any desired generator W₀. The resulting θ_t maps D onto D, has the same Beltrami coefficient as g_t and derivative V+W₀. Stoilow factorization gives f_t=g_t∘θ_t^-1 holomorphic on D. Its marked points are precisely θ_t(p), with their local multiplicities preserved (near the marks the perturbation equals f, and the straightening is conformal). Thus f_t is an actual admissible competitor, not just a formal tangent vector. Full principal-solution and reflected-field details: R59A_DIRECT_VARIATION.md and R59D_REFLECTED_FIELD.md.

## 9. Stationarity and terminal contradiction

At active marks p with |p|=r, the radial velocities are Re(conj p(V(p)+W₀(p))). If all were negative for some c,W₀, then small positive t would decrease the radius, including the inactive marks by continuity. The linear subspace of these joint velocities therefore avoids the strictly negative orthant. Finite-dimensional separation gives a common nonnegative family of weights λ_p summing to one annihilating the entire subspace. Disk-automorphism directions imply Σ λ_p p=0; the c directions imply

Q(d)=Σ λ_p[conj(p)/(p-d)-r²conj(p)²/(1-d conj(p))]=0.

Indeed χ=0 at the marks and Re(conj p V(p))=-Re[c(conj p/(p-d)-r²conj(p)²/(1-d conj(p)))]. Drop zero weights; the support has k≥2 by its barycenter. Put u_i=p_i/r, τ=d/r. Set G(z)=Σ λ_i(1+z conj u_i)/(1-z conj u_i). Barycenter cancellation gives

Q(rτ)=(G(τ)-G(r²τ))/(2τ²)

with removable value at τ=0. If |τ|≥1, away from poles (d is not a mark), Re G(τ)≤0 whereas Re G(r²τ)>0 since |r d|<1. Thus |τ|<1.

The rational function B=(G-1)/(G+1) is a finite Blaschke product: Re G>0 on D and its boundary values are purely imaginary except simple poles at the support, where B extends with value 1. Divide B by the finite product of its disk zeros and apply the maximum principle to the quotient and its reciprocal. Its degree is exactly k, because the rational degree is at most k and B takes value 1 at k distinct support points. Moreover B(0)=B'(0)=0. The two-support case would give B(z)=η z², and the divided difference (B(τ)-B(r²τ))/τ²=η(1-r⁴) cannot vanish, including at τ=0. Thus k=3 and all three marks are active.

Rotate the normalized singleton 1-point to 1 and call the two zero coordinates u,v. Write B(z)=η z²(z-a₀)/(1-conj(a₀)z), |a₀|<1. Comparing the roots of B(z)=1 gives a₀=1+u+v. The canceled equation Q=0 is equivalent to

-r² conj(a₀)τ²+Cτ-a₀=0,
C=(1+r²+r⁴+r²|a₀|²)/(1+r²).

If a₀=0 then τ=0. Otherwise put τ=κ a₀ and solve the real quadratic P(κ)=-r²|a₀|²κ²+Cκ-1. P(0)<0 and P(1)=r⁴(1-|a₀|²)/(1+r²)>0. Its first root is in (0,1); the product of the roots is 1/(r²|a₀|²), so the second root would give |τ|>1. Therefore τ=(1-e)a₀ with

0≤e≤ r⁴(1-|a₀|²)/(1-2r²)<10^-6(1-|a₀|²),

also valid with e=0 if a₀=0. The identity P(1)-P(κ)=(1-κ)(C-r²|a₀|²(1+κ)) gives the stated bound.

Put D₁=1+u,D₂=1+v. Both are nonzero since |a₀|<1. The denominators τ-u=D₂-ea₀ and τ-v=D₁-ea₀ have relative shift |ea₀|≤δ|D_i|, δ=10^-5, because 1-|a₀|²≤2|a₀-u| and likewise with v. For each D_i, Re(1/D_i)=1/2. If both |D_i|≥1/4, the change in each inverse has modulus ≤4δ/(1-δ), so the real part of their sum is >.99. If the smaller |D_i|<1/4 and the larger ≥1/2, the reverse triangle bound is 4/(1+δ)-2/(1-δ)>.99. In the remaining case both are <1/2, hence Re a₀=-1+(|D₁|²+|D₂|²)/2<0. Each shifted reciprocal has real part at least 1/[2(1+δ)²]; their sum again exceeds .99. These cases cover arbitrarily close marks and require no separation hypothesis. Rescaling and rotating back yields

r |1/(d-a)+1/(d-b)| > 99/100.

But f'(d)=0 and f(d)≠0 imply H_f'(d)/H_f(d)=-1/(d-a)-1/(d-b). The uniform estimate §7 implies r|H_f'(d)/H_f(d)|<4/5 since |d|<r₀ and r<r₀. Contradiction.

## 10. Conclusion and reproducibility

If the preceding analytic arguments and exact arithmetic implementation are sound, a minimizer with A₂<μ cannot exist: §2 reduces to G1/G8, §6 excludes G8, and §§7–9 exclude G1. Together with A₂≤μ this gives the desired equality. This is an end-to-end *classical proof candidate*, with no newly assumed stationarity, moment, target coefficient, or source-lift inequality. Its claims of mathematical soundness must still be checked independently. In particular a kernel check of the actual functions and all analytic dependencies has not been completed.

Run from repository root:

    python3 research/check_mu.py
    python3 research/check_r66_trace.py
    python3 research/check_r56_finite_core.py
    python3 research/round/r65_point_boxes.py
    python3 research/round/check_r65_g1_boxes.py
    python3 research/round/check_r65_g8_boxes.py
    python3 research/G1/check_geometry.py

Observed CI 49789454061 (df68249b) passed existing mandatory arithmetic, active library compilation, dependency axiom audit, but failed the publication gate: no Goldberg.goldberg_final. The new trace comparisons were reproduced with exact Fraction arithmetic independently in R66; the new trace script and the finite-core script are also being added to mandatory CI. A separate run 49788313193 passed the (3,1) point/DFT31 numeric audit; the longer run 49789446963 including the new actual G1/G8 points was canceled, so do not mark 68 point theorems as kernel verified.

Formal work: actual Fourier reconstruction, root filtering, global envelope, periodic log/reflection, actual configuration logs and normalized source deficit have individual standard-axiom audit evidence. The revised Bessel projection and fixed modular axes have source patches, not yet observed green results. The actual DFT/alias application, numerical projection and variation must be integrated, and geometric/existence steps linked, in one compatible Lean environment. No core gate or release criterion is relaxed.

Independent review should concentrate on §2 finite-core lift/area comparison, §§3–5 monodromy/alias/actual source and rigorous interval semantics, §6 signed cancellation, and §§8–9 realized variation and stationarity. Literature attribution: BE cited above; standard theta identities, hyperbolic surface geometry, Cauchy/Laurent theory, Poisson–Jensen, measurable Riemann mapping, principal Cauchy/Beurling representation and Stoilow factorization. See the supporting notes for their detailed derivations. The paper has not been submitted, refereed or accepted; do not claim a solved conjecture based only on this internal synthesis.

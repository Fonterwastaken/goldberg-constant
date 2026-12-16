# R94 — simpler actual modular approximation

Status: classical error estimate, exact rational replay, new uncompiled Lean source. We deliberately prefer the larger but sufficient bound .81 over the sharper R90/R93 .8 because the proof uses existing Mathlib exponential inequalities. This is not a proof of the whole conjecture.

Let r0=51/2000, R0=sqrt(r0), R=.159688>R0. Use the actual degree-one strip map and periodic logarithm of R85/R92. On the central circle write the nonconstant composition as
g(z)=C+2u(z)+sum_{n≠0} B_n(z) exp(nu(z)), 
B_n(z)=A_n exp(2π i n c) z^n, |z|=1,
where c is the complex mean of the source displacement. Its real part need not be normalized: it contributes only unit phases. C absorbs the constant mode and the winding mean.

Write v for the source series restricted to |n|≤3, with zero mean. The source deficit estimates give |u|,|v|<.76, |u-v|<.003 uniformly. The target coefficient estimates and signed DFT interval bounds of R88 give W_n≥|B_n| exp(|n|*.76) for all n≠0, with
- sum_{|n|>4} W_n < .443 (geometric tail beyond 16);
- sum_{1≤|n|≤4} |n| W_n < 23.3;
- sum_{1≤|n|≤4} |B_n| 2(|n|*.76)^9/9! < .0036;
- 2*.76+sum_{1≤|n|≤4}W_n <18.
All numerical inequalities follow from the R88 interval inputs and are reproduced by check_r94_simple.py. Local replay using the previously extracted signed endpoints gave .442903432, .002989056, 23.284628538, .003539254 and 17.135439283 respectively (rounded upwards here).

Let T8(x)=sum_{k=0}^8 x^k/k!, and define
P(z)=C+2v(z)+sum_{1≤|n|≤4} B_n(z) T8(nv(z)).
For retained n, |n(u-v)|≤.012<1, so Mathlib's Complex.norm_exp_sub_one_le and exp addition give
|exp(nu)-exp(nv)|≤2|n||u-v| exp(|nv|).
Since |nv|≤3.04<5, Complex.exp_bound' with n=9 gives
|exp(nv)-T8(nv)|≤2|nv|^9/9!.
By the triangle inequality, splitting the actual convergent series into its retained finite modes and complement,
||g-P||∞ ≤ .443+2*.003+2*.003*23.3+.0036 = .5924 < .593.
This uses no Bessel inequality, no bespoke sharp exponential Lipschitz bound, and no differentiability of a family of functions.

The polynomial P has support in [-28,28]. The nonconstant coefficient mass is bounded by 2||v||_1+sum |B_n|exp(|n| ||v||_1)<18, where the source estimates give ||v||_1<.76. This follows by the triangle inequality for finite coefficient convolution, ||pq||_1≤||p||_1||q||_1; constants in P are irrelevant to its positive derivative projection. Here B_n includes z^n, and the magnitude of its Laurent coefficient is constant on the circle. The finite recurrence is exactly the one in R48/R88 and R93.

Apply R90/R92 Cauchy projection. Its residual contribution is ≤.593 R/(1-R²), and the finite positive polynomial tail after degree 6 is ≤18·7R^7. The sum is <.0976. The maximum corrected R88 finite recurrence with its previous allowance removed is .712012636. Thus the sufficient G1 bound is <.809612636 (or ≤.809612636 using rounded endpoints) <.81<.99. The original R89 contradiction interface at .81 is unchanged. The estimate can be applied on the enlarged enclosing radius r0, even when the actual minimizer radius r is smaller, so the scale in R92 is r0, not the unknown r.

The new Lean candidate R94SimpleApproximation.lean derives the pointwise approximation for an actual HasSum and a nonnegative summable majorant, uses the pinned standard exponential estimates, and explicitly treats the complement of the retained finite modes. R94SimpleBudget.lean connects the relaxed allowance to the same corrected finite recurrence. R93FiniteProjection.lean now has a generic residual-budget theorem retaining the R93 interface.

Remaining G1 formal obligations: instantiate the actual HasSum from R85 (remove the constant mode), derive the source u norm and truncation bound from the actual source deficit, establish the scalar/interval majorants from the actual DFT boxes and tail, and identify the finite positive coefficients of P with R48's compCoeff and A inputs including the finite coefficient mass inequality. These are not new postulates in the classical calculation, but are still unverified in Lean. In particular the entire R94 candidate must pass the kernel. No unconditional theorem or independent review is claimed.

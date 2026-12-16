# R52: explicit logarithm increment and actual G1 factorization

No full gate closed. Source-level proofs await CI. This iteration intentionally does not add another numerical certificate.

## D02 / D04: avoid the argument-principle contour for counting multiplicities

Let c be an actual Configuration enclosing r>0 and let f=P H be its finite zero factorization with P(z)=product_(a in s)(z-a)^k(a) and H holomorphic and zero-free in the disk. Take holomorphic logarithms G of H and J of the function 1-z on the unit disk; these exist by the pinned upstream theorem exists_log_of_ball_of_ne_zero. Write p=2 pi i and use the vertical strip log r < Re w < 0. For every mark |a/exp(w)|<1. The formula

L(w) = G(exp w) + sum_(a in s) k(a) [ w + J(a/exp w) ]

defines a holomorphic logarithm of f(exp w) on the strip. Exponentiating gives f(exp w) because exp(w+J(a/exp w))=exp w-a. All terms except the linear w are unchanged under w->w+p. Hence L(w+p)-L(w)=p sum k(a). This is an exact winding computation (the logarithm lift increment divided by 2 pi i) without computing an integral or assuming an argument-principle equality. Applying the same construction to f-1 using its actual finite local orders yields the second increment. This is also the starting point for the analytic Laurent projection: subtract mass*w and expand J(z)= -sum_(n>=1) z^n/n, up to an irrelevant constant. The negative coefficients come exclusively from the zero polynomial; G(exp w) supplies nonnegative frequencies only. The series representation and the comparison of modular peripheral generators to these two increments still require formalization. ConfigurationLogLift.lean is new upstream source; no kernel pass claimed.

## D07: remove separate hypotheses about simple marks and the factorization

For a G1 Configuration, the total mass is 3 and the total cardinality is 3. Every local order is a positive integer. Since each fibre card is bounded by its mass, equality of total card and mass forces equality fibre by fibre and then every local order is exactly 1. Orient so the zero mass is 2. There are exactly two distinct zeros a,b; the actual finite factorization reduces to f=(z-a)(z-b)H with H holomorphic and zero-free. This eliminates the need to supply a,b,H or simplicity separately to the already checked R43 theorem. The Fourier derivative bound for this actual H is the sole analytic premise left in the critical-point step, apart from choosing the enclosing circle strictly outside the marks. The new R52G1Factor Lean source is uncompiled.

## CI defects

Completed run 49755205879 failed on R45ArraySoundness and R45WindingIntegral, with standard axiom dependencies for all five R43 theorems. The most recent main branch still contained the old problematic contour multiplier and untyped constant function. Replace the former by the first power of zeroPolynomial and specify the constant function value. For the array, avoid broad simp and use the already derived cast and index identities. These are attempted repairs, not verified fixes. Earlier R47–R51 runs are still pending. No new verified theorem asserted.

## All remaining groups

D01: published BE representation and rational harmonic comparison still require actual conformal witness in Lean. D02: generator correspondence and peripheral exclusion. D03: trace/length bound on actual monodromy. D04/D05: actual Fourier/Laurent and interval evaluator soundness. D06: normal-family limit preservation, including collisions. D07: actual uniform bound. D08: flow/Beltrami correction and stationary data. Keep gates 0/8, 0/8, 0/1, 0/2. Neither original theorem nor acceptance criteria changed.

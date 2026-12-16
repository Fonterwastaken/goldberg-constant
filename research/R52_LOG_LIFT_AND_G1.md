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

## D06: reuse the log increments to eliminate constant limits

This gives a direct classical argument that avoids the contour argument principle for excluding constant spherical limits. Fix R with r1<R<1, where r1 encloses every mark of every member of the sequence, and parametrize C_R by exp(w(t)) with w(t)=log R+2 pi i t, 0<=t<=1. For each member use the two strip logarithms L0,L1 above. Their increments are 2 pi i m and 2 pi i n, respectively. If two continuous logarithms exponentiate to the same nonvanishing path, their difference lies in 2 pi i Z, and connectedness of [0,1] makes that difference constant. Therefore their increments agree. In particular any closed continuous logarithm forces the corresponding increment to vanish.

If the subsequential spherical limit is a finite constant C, choose v in {0,1} such that C-v != 0. Spherical uniform convergence on C_R to C implies Euclidean uniform convergence there. Eventually |(f_j-v)/(C-v)-1|<1/2 on C_R; the principal log of this quotient is defined continuously and is closed on the circle. Adding a fixed log(C-v) gives a closed log of f_j-v, contradicting its nonzero increment.

If the spherical limit is identically infinity, then min_(C_R)|f_j| tends to infinity. Consequently f_j/(f_j-1)=1+1/(f_j-1) lies in the disk of radius 1/2 about 1 for large j. It has a closed principal log on the circle, whereas L0-L1 gives a logarithm with increment 2 pi i(m-n) !=0. This is again impossible.

A nonconstant spherical meromorphic limit has no poles on the annulus: choose a small closed disk around an alleged pole whose boundary avoids all poles and lies inside the annulus. On that circle the finite limit yields Euclidean uniform convergence and uniform boundedness. The maximum principle bounds every f_j throughout the disk, contradicting spherical convergence to infinity at its center. Thus convergence on each intermediate circle is Euclidean uniform. The maximum principle applied to differences f_j-f_k extends the Cauchy property to every compact subdisk; the resulting holomorphic limit is not constant because its restriction to the annulus is not constant. Rouche on an intermediate circle and on small disjoint circles around its marked points preserves the masses and local orders. For the minimizing G1 sequence the radii of the marks converge to the infimum, so no limiting mark lies outside that infimum (Hurwitz or Rouche on a small disk disjoint from the eventual marks). Opposite labels cannot collide. A collision of the two zero points gives a legitimate two-point Configuration at radius below mu, contradicting the definition of mu. This is the remaining classical compactness argument, now phrased with the same explicit logarithmic lifts used for D02. Still not a kernel-checked construction of a minimizing Configuration; no D06 closure claimed.

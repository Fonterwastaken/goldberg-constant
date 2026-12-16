# R53 — stationary support integration and dependency audit

Status: partial progress only. The new Lean source has not been compiled. Gate counts remain 0/8, 0/8, 0/1, 0/2.

## D08: integrate the existing finite algebra rather than re-prove Blaschke classification

The direct three-point numerator route already exists in R21Foundations, R36StationaryKernel and R37Barycenter; the older source was confirmed in run 49755205879 with standard axiom dependencies (although the whole build failed). This is not a new identity. The new work connects those pieces to nonnegative stationary weights, including degenerate supports.

For two normalized unit marks x,y and nonnegative l,m with l+m=1 and lx+my=0, taking norms gives l=m=1/2 and y=-x. The two-support stationary equation (after multiplying by two) is

x^2/(1-tx)+x^2/(1+tx)
 = s^2[x^2/(1-stx)+x^2/(1+stx)].

Clearing nonzero denominators gives 2 x^2(1-s^2)=0. For s=r^2, 0<r<1, this is impossible, including t=0. Thus with three available normalized distinct unit marks, no weight can vanish: setting any one weight zero reduces to the two-point contradiction. A singleton support is also impossible by the barycenter constraint. This argument never assumes a uniform point separation.

For three positive weights set x=conj u,y=conj v,z=conj w, and let a=u+v+w. The first moments of x and their conjugates vanish. Write P(t)=prod(1-tx). The weighted Cauchy numerator is D(t)=1-conj(a)t. Direct multiplication gives P(t)=D(t)-xyz*t^2*(t-a). The numerator for the stationary kernel is xyz*(t-a). The denominator D(t) cannot vanish on the closed unit disk: away from poles the weighted reciprocal sum has real part at least 1/2; at a pole only the corresponding positive-weight term survives in D. Hence |a|<1. The equality K(t)=r^4 K(r^2 t) then cancels directly to the existing R20 equation, including t=0. After rotation w=1, R19 yields t=(1-e)a, 0<=e<=10^-6(1-|a|^2).

R53StationaryAssembly.lean adds four source-level theorems implementing this assembly. The last theorem uses the actual R19, R20, R21, R36 and R37 statements; it assumes the finite stationarity equation and the interior bound (the latter has a verified generic R36 lemma). It does not construct an extremal function or realize a quasiconformal variation. Thus G07/D08 remain open.

## D01–D03, G01/G02/G05/G06: classical route versus formal route

Rechecked Bergweiler–Eremenko, arXiv:1111.2296, Theorems 1.3–1.5, Corollaries 5.1–5.2, and the proof on pp. 18–20. The published classification and radial-slit estimate already give the classical reductions to three words once the exact cutoff is proved. For the formal route retain the original universal gates and R48 scalar slit contradiction: the literature does not supply a Lean theorem. The exact conformal witness and harmonic comparison still need to be transported into Lean. No priority claim.

## D04/D05: do not confuse exact arithmetic with analytic proof

No new numerical certificate added. R50/R51 still need a genuine sound interval evaluator for actual complex exp/log/trig/theta, the actual Fourier recovery and alias relation, and the Wiener majorization. The candidate classical proof specifies these steps but the formal obligations remain real.

## D06/D07: remaining minimal dependencies

R52's explicit log increments remove the need for contour integrals in the constant-limit exclusion; the R45 boundary nonconstant lemma is also checked. The formal minimizer construction is still open. R43's five critical-point statements are checked individually, but R52's actual factorization and the Fourier bound must be integrated to apply them.

## Infrastructure and release

R47–R52 CI runs were queued/in progress when checked. Completed 49755205879 failed on older contour/array modules; R52 attempted repairs, not yet validated. No local Lean executable. No unconditional theorem or independent review. This iteration intentionally integrates existing checked algebra instead of adding another unrelated certificate.

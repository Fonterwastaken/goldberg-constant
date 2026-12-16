# R87 — actual integrated failures, exact trace-14 shortcut, compact surgery

Status: NOT a verified solution. No unconditional final theorem or independent review is available.

## P0: observed source failures

Unified run 49899305570 completed unsuccessfully. Its actual logs record 78 failed module builds: 2 primary failing modules and 76 downstream missing-import errors. R17.lean:22 failed rewriting the derivative because the unified Mathlib version kept pointwise function multiplication in the expression. Explicitly change the equation to the lambda-expression before rewriting. PrincipalLinearDisplacement.lean:79 contained a malformed indentation in the restricted-volume equality; use a single simp-only proof of the defining identity. Source fixes committed. Neither fix is claimed kernel-accepted until a new run confirms it. The diagnostic root regression step reports both separately; the original strict full compilation and final theorem gates are retained. The trigger now includes all project Lean sources. Latest integrated run 49907376766 and active audit 49907376690 are in progress.

## P1: exact exclusion of trace-14 profiles using a published theorem

Bergweiler–Eremenko, Goldberg's constants (2013), equation (1.5) and Theorem 1.3, https://arxiv.org/abs/1111.2296, give a common annular constant a = exp(-pi^2/log(7+sqrt(48))) for (4,1) and (4,3), and a lower bound rho(f) >= a*(1+sqrt(1-16*a^(2q)))^(2/q), where q is the number of distinct marked points. For either profile, 2<=q<=7 because both fibres are nonempty and the number of distinct points is bounded by the total mass.

Exact rational Taylor checks in check_r87_trace14.py give 13/5<log(7+sqrt(48))<3. Since 3<pi<22/7, we have 3<pi^2/log(7+sqrt(48))<19/5. Furthermore exp(19/20)<259/100 and (259/100)^4<500/11, so a>11/500; exp(3)>4 gives a<1/4.

Thus 16*a^(2q)<16*(1/4)^4=1/16, and 1+sqrt(1-16*a^(2q))>7/4. Because (7/6)^7<(7/4)^2 and q<=7, the factor raised to 2/q exceeds 7/6. Therefore rho(f)> (11/500)*(7/6)=77/3000>51/2000. All the stated rational comparisons have been locally executed successfully. This gives exact classical exclusions using the published analytic theorem. It does not formalize that theorem. The round-annulus Fourier-only route remains a separate alternative for the strict Lean proof; do not require both routes.

The remaining classical numerical targets are (3,1), (3,2) and the derivative bound for (2,1); the full source-to-certificate bridges remain unverified. R84–R86 local exact checkers independently rerun and passed. Their arithmetical success does not prove analytic applicability.

## P2: actual compact perturbation

R87CompactSurgery.lean adds two candidate theorems. Let K be a nonempty compact subset of the disk disjoint from marked fibres, and P continuous on K and zero outside K. Set m=min_K min(|f|,|f-1|)>0, M=max_K|P|, epsilon=m/(2(1+M)). If |t|<epsilon, then f+tP cannot reach 0 or 1 anywhere on K, since |tP|<m. Off K the map is unchanged, and each original marked point has a neighborhood disjoint from K. The exact two fibres and local functions at their points are therefore preserved. At an unmarked critical d, the holomorphic divided difference of f' gives the removable extension of f'(z)/(z-d) on a disk about d. These facts address real sub-obligations; they do not establish the smooth surgery, uniform Beltrami estimates, or realized disk-preserving straightening. Both new Lean declarations still await acceptance.

## Remaining closure: eight work packages, not a percent estimate

1. Complete integrated compilation and strict dependency audit (two primary observed root errors patched, others may appear).
2. Kernel-verify actual minimizer attainment (classical existence is known).
3. Kernel-verify strict cutoff mu<51/2000 using a genuine two-point witness.
4. Actual global monodromy classification, including real winding and length bound.
5. Apply actual analytic Fourier/Jensen/derivative estimates to the original configurations; choose one complete route for the trace-14 profiles.
6. Realized disk surgery and actual stationary obstruction.
7. Unconditional terminal declaration Goldberg.goldberg_final and standard-only transitive dependency audit.
8. Independent expert review and publication/priority check.

This is five mathematical/analytic formal obligations, one build integration obligation, one terminal formal proof gate and one external publication gate. They are grouped work packages, not eight known minor errors. No justified percentage or completion date is available. The final theorem remains absent; the earlier 264 active declarations/67 modules count is an historical successful active audit only, not a claim that the current unified environment passed.


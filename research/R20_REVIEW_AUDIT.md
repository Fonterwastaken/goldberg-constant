# R20 independent-review readiness audit — 2026-12-16

Status: candidate only. No unconditional Lean theorem, no external referee report, no confirmed priority. Do not announce a solved problem.

## Checks completed in this pass
- Re-read R17 §§2–8, and the G8 Jensen checker. In the reviewed algebra the two-line Fourier inversion gives the signs in (3.1), and the negative Laurent moments are contributed entirely by the zero factors. These observations are a same-project audit, not a proof of all the analytic assertions or an independent referee report.
- Rechecked the stationary Blaschke polynomial by symbolic expansion, including t=0. In the collinearity equation, the real and imaginary component elimination gives the factor (1-r²|t|²) times the real-plane determinant. Both identities passed separate symbolic checks.
- Added Goldberg/R20Blaschke.lean to connect the cancelled Blaschke equation to the normalized reciprocal gap without assuming the small shift. This module and the parser correction in R19Complex remain subject to actual CI.
- Rechecked Bergweiler–Eremenko's original paper, arXiv:1111.2296, §§7–8, including the two removed tangent disks and the harmonic-measure representation. Their theorem 1.5 identifies the two-point infimum used in the model. The harmonic comparison in MU_CUTOFF.md still needs formalization.
- Literature search: Eremenko's current list (https://www.math.purdue.edu/~eremenko/uns1.html) lists Goldberg's constant and relatives, edited October 16, 2026. No later verified solution was found in the searched sources. This is not a comprehensive priority certification.
- R17 run 49684589514 passed. R19 run 49685825922 passed the exact arithmetic stage but failed compilation because of a Lean parser ambiguity in R19Complex. This has been corrected; check runs 49687011740 and 49687107496 for the observed results.

## Remaining proof obligations
The real obstacle is not the final inequality 0.6 < 0.99. The current Lean assembly still takes ReductionInputs, mu cutoff, G8 analytic exclusion and G1AnalyticInputs. The first-variation theorem must produce the stationary equation and the Blaschke structure in the actual configuration model; the modular Fourier and Poisson–Jensen bounds must be proved with a kernel-checked soundness chain; the geometric reduction and exact mu bound must be formalized. None was discharged by this audit.

The pinned Mathlib v4.19.0 source-tree inspection found no specifically named modules for Beltrami/Montel/Rouche or modular lambda uniformization. This is a library coverage signal, not proof that no related lemmas exist. Full formalization will require substantial additional analysis development or verified libraries.

The external review request should present the work as a candidate and disclose substantial AI assistance. No external acceptance or response has been obtained. The exact publication gate remains mandatory.

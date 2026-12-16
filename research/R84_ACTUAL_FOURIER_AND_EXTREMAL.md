# R84 — actual target Fourier recovery and extremal bridge

Status: candidate formalization, not a closed conjecture. The observed R83 active-library run 49894336127 passed 264 dependency declarations across 67 modules and failed the mandatory publication gate because Goldberg.goldberg_final is absent. R83 unified run 49899305570 was still building the common environment at the R84 checkpoint.

## Actual mathematical refinement

Write A_n for the central holomorphic coefficient and B_n(y) for the actual real-log coefficient on the line y. At outer heights ±Y, the established two-height equations give
```
|A_±n| ≤ 2 C Q/(1-Q²), Q = exp(-2π n Y), n>0.
```
At inner heights ±y, q=exp(-2π n y), the exact equations give
```
2q B_n(y)  = q² A_n + conjugate(A_-n)
2q B_n(-y) = A_n + q² conjugate(A_-n).
```
If Q≤q0<1 and 2C≤M(1-q0²), both inner coefficients are at most M Q/q. Thus an upper bound qa for exp(-2π(Y-y)) implies M qa^n for both inner lines; conjugacy gives every signed nonzero mode. This avoids separately bounding exp(2πny) and eliminates the externally supplied actual coefficient envelope.

For the actual axis T(w)=b+a(i exp(Lw)-1)/(1+i exp(Lw)), with 0≤x≤1/2,
```
Im T(x+iy)=2a cos(Ly)/(exp(Lx)+exp(-Lx)-2 sin(Ly)).
```
If 1≤a≤2, exp(L/2)≤K, cos(Ly)≥c>0, |sin(Ly)|≤s<1, the continuous height is between 2c/(K+1+2s) and 4/(2-2s). The actual modular symmetry gives the other half-period. The global modular envelope then gives the continuous real-log bound.

| Profile | Y | K | c | s | C | M | q0 | qa |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| (2,1) | 2/5 | 6 | .14 | .99 | 700 | 1500 | .083 | .113 |
| (3,2) | 1/4 | 10 | .4 | .92 | 300 | 640 | .21 | .29 |

The wider q0 values do not change the existing alias budgets qa or the downstream coefficient boxes. The independent Python fraction checker passed both profiles locally, including root intervals, strip heights, trigonometric bounds, global log budgets and Taylor exponential inequalities.

## New source files

- research/numerics/R84FourierEnvelope.lean: eight audited public declarations, including the actual signed coefficient envelope and profile wrappers.
- research/numerics/R84AxisEnvelope.lean: nine audited public declarations, including actual continuous line bounds and both unconditional target-box statements R79Profile21.r84_actual_boxes and R79Profile32.r84_actual_boxes.
- research/upstream/R84ExtremalBridge.lean: five audited public declarations. Conditional on the R83 proof of attainment being kernel-accepted, the actual minimizer has positive radius, an active mark, and at least three distinct marks under A₂<μ. Its variational no-descent theorem needs a realized family only, not an assumed abstract minimality inequality.
- research/check_r84_envelope.py: independent exact rational replay, not an axiom or a substitute for kernel compilation.

The strict integrated workflow at commit c18d13843d7b1c37d9cfadd7b226fb5067d8d382c996bcb0f0329cb8eb24ffaa includes these modules and the replay without changing the final theorem gate. Run https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49901324270 was queued at the checkpoint. All 22 public declarations are source candidates only; zero newly kernel-verified declarations are claimed.

## Still open

- D01: actual conformal two-point witness and cutoff in the unchanged model.
- D02/D03: actual winding-to-deck word identification, global trace reduction, and classification for arbitrary configurations.
- D04: kernel validation of R84 and actual source-to-target modular identification, including winding and shift, and trace-14 target coefficients.
- D05: actual source composition, analytic projection and application of all five numerical profile bounds. Neither G1 nor G8 is excluded solely by the new target coefficient boxes.
- D06: R83 attainment still awaits integrated compilation. R84 adds the downstream extremal interfaces.
- D07: apply the actual Fourier derivative bound at the actual configuration.
- D08: construct the smooth compact surgery, explicit disk coordinate, reflected MRMT correction, actual family and stationarity. R84 only supplies actual infimality and the no-descent interface.
- F01: exact unconditional Goldberg.goldberg_final and standard-only transitive dependency audit.
- P01/P02: independent mathematical review and publication/priority checks.

No global gate is newly closed. The source improvement narrows the Fourier hypotheses and connects attainment to stationarity, not a proof of A₂=μ.

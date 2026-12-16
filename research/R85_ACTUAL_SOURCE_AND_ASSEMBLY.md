# R85 — actual source, full target tails and minimum assembly (2026-12-16)

## Status and scope

This is a candidate-source checkpoint, NOT a proof of the conjecture. The observed R83 active library baseline is 264 audited declarations across 67 modules (run 49894336127); its mandatory final theorem gate failed. R84 adds 22 candidate declarations, and R85 adds 32 candidate declarations in six modules. These counts must not be added to the verified active-library count. No new R85 kernel acceptance is claimed. No sorry/admit/axiom placeholders occur in the six new source files.

## Source additions

| File | Candidate declarations | Purpose |
|---|---:|---|
| upstream/R85SourceBridge.lean | 4 | Actual configuration lift, degree-one normalized source map conditional on the fixed-axis conjugation, both winding masses, exact logarithm identity |
| upstream/R85MinimumAssembly.lean | 3 | Quadratic-error radial descent, minimum no-descent, conditional terminal assembly at an attained minimizer |
| numerics/R85FullTarget.lean | 5 | Same periodic logarithm with finite coefficient boxes and original central decay budgets for (2,1) and (3,2) |
| numerics/R85Trace14Axis.lean | 10 | Fixed matrices and actual axis/deck/log/reflection identities for (4,1) and (4,3) |
| numerics/R85Trace14Envelope.lean | 7 | Actual continuous height and central coefficient envelope for trace 14 |
| numerics/R85ActualComposition.lean | 3 | Signed height factor, actual Laurent reconstruction, composed target series subject to convergence |
| Total | 32 | All awaiting integrated Lean verification |

The original coefficient budgets .082, .208 and .285 are essential downstream; the slightly wider R84 alias rates are NOT silently substituted for them. The original R85 central budgets are 1500*.082^|n|, 640*.208^|n|, and 660*.285^|n| for the respective profile groups. This checkpoint does not change the final theorem gate or original Configuration/A₂/μ definitions.

## Reproducible arithmetic evidence

Run python3 research/check_r85_budgets.py. Local execution produced:

    PASS central tail 21
    PASS central tail 32
    PASS central tail 14
    PASS trace-14 geometry (41 and 43)
    PASS all five signed representative matrices

R84 exact rational replay also passed both residual profiles. The tests check exact rational inequalities and matrix identities, NOT the analytic bridges or global minimizer classification.

## Remaining logical obligations

1. D01: construct the actual two-point conformal witness proving the exact cutoff in the original model.
2. D02/D03: prove that every relevant actual minimizing configuration gives one of the classified monodromy words, with correct signed representative, winding and multiplicity. Bergweiler–Eremenko's published classification is a classical source, not a kernel theorem in this repository.
3. D04: apply actual target bounds at all relevant profiles, including finite coefficient boxes for trace 14 and the source normalization/shift bounds.
4. D05: prove and apply actual source convolution, tail and projection identities, Poisson–Jensen and derivative inequalities so all numerical exclusion certificates apply without supplied arrays.
5. D06: finish R83 attainment verification in the same Lean environment.
6. D07/D08: construct the smooth compact perturbation, actual disk coordinate and reflected Beltrami correction, preserve marks and multiplicity, establish the realized family with quadratic error, and derive the requisite stationary weights and G1 normal form. R85 no-descent does not supply these analytic hypotheses.
7. Instantiate the terminal conditional assembly, prove Goldberg.goldberg_final : Goldberg.A₂ = Goldberg.μ and audit its full dependency closure.
8. Independent expert review and priority verification.

The conditional assembly at an attained minimizer is chosen to avoid requiring stationarity for all configurations. The classical published classification route applies to the actual extremal, not automatically to every configuration. These choices do not weaken the unconditional final theorem.

## CI evidence

- R83 unified 49899305570: dependency environment completed successfully; source compilation in progress.
- R84 unified 49901324270: dependency build in progress.
- R85 unified 49903760514 at d68b338c8a516c975851b8500e8ec23e5d370b1d18aa983b2ab00cb6b820fc85: dependency build in progress.
- All final theorem gates pending in these integrated runs. The previous observed active-library gate failed.

The integrated workflow includes all six new modules and exact arithmetic replay, retains the original final theorem gate, and requires standard-only dependencies. No global proof gate is marked closed. Core obligations 0/8, shared dependencies 0/8, unconditional release 0/1, publication 0/2. These are counts of fully established obligations, not estimates of proof completion.

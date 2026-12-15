# Goldberg A2 — R6 formalization draft

**Status: UNCOMPILED Lean source. NOT a proof of the Goldberg conjecture.**

The repository makes the proof obligations explicit. It contains an exact model of a holomorphic function with finite marked sets and certified local orders, a conditional reduction to G1/G8, and arithmetic implications of the R4/R5 bounds. The equivalence of the local factorization model with the usual analytic notion of multiplicity is not itself formalized. The two-point infimum `μ` is identified mathematically with Bergweiler–Eremenko's extremal value by their Theorem 1.5 and construction; the identification with their covering map is not Lean-proved here.

## Build and verification

Lean/Mathlib pinned to v4.19.0 (chosen for reproducibility, not because this build has been tested). Install elan and then run:

```sh
lake update
lake exe cache get
lake build
lake env lean Goldberg/Reduction.lean
lake env lean Goldberg/Bounds.lean
lake env lean Goldberg/Arithmetic.lean
python -m pip install -r requirements.txt
python verify.py
```

The GitHub workflow is manual (`workflow_dispatch`) so pushes do not automatically consume Actions minutes. No build was run on GitHub in this iteration. The local environment lacks Lean/lake, and downloading the toolchain failed with DNS resolution failure. `verification.txt` records the successful Python run only. The archived Lean files are not included in the default build.

## Main declarations

- `Configuration`, `HasOrder`, `A₂`, `μ` — finite marked preimages, multiplicity witnesses and exact infima of enclosing radii; no rounded target value is substituted.
- `residual_profiles` — combinatorial elimination from explicit hypotheses.
- `counterexample_cases` — conditional reduction for holomorphic configurations.
- `goldberg_iff_residual` — conditional equivalence of `A₂ = μ` and `BoundG1 ∧ BoundG8`.
- `conditional_global_lower` — R4 global bound conditional on the specified analytic inputs.
- `residual_radius` — R5 G8-only lower bound, conditional.
- `power_certificate`, `radical_lower`, `r4_numeric`, `r5_numeric` — arithmetic implications for the analytic slit inequality; exp upper estimates remain explicit inputs (Python verifies rational Taylor certificates).

The new source declares no custom axioms or proof placeholders. This is a source inspection statement, not a compiler result; `#print axioms` commands are provided for future compilation. The propositions `ReductionInputs`, `LowerInputs`, and `G8Inputs` are unproved hypotheses, not established theorems. A proof of an implication given them does not verify them.

## Remaining mathematical and formal obligations

| Obligation | Mathematical status | Lean status |
|---|---|---|
| Finite orders and usual Goldberg class equivalence | standard analytic fact | missing bridge |
| Two-point candidate and exact μ identification | published BE 1.4–1.5 | missing |
| Trace exclusions, R1 | derived from BE | assumptions |
| Finite-core and cusp-tail estimates, R3/R4 | proof drafts | assumptions |
| G8 radius restriction, R5 | proof draft | assumption |
| All separated G1 configurations | open in project | missing |
| All residual G8 configurations | open in project | missing |
| Arithmetic bridge | elementary proof / Python exact checks | source drafted, not compiled |

No theorem of the form `A₂ = μ` without hypotheses is claimed. The strongest final declaration is a conditional equivalence, not a solution. No claim of novelty or first priority.

## Reference

W. Bergweiler and A. Eremenko, *Goldberg's constants*, J. Anal. Math. 119 (2013), 365–402, https://arxiv.org/abs/1111.2296. Earlier project drafts and verification scripts are included in `archive/` for traceability, not as certified proofs.

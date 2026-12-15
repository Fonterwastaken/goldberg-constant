# Current proof status — R9

- Full conjecture A₂ = μ: unresolved. No claim of priority or independent peer review.
- R8 and exact cutoff certificate: CI passed at ac211fd3550f3e462bba10f12739c60f7c0c4a2b3ba147701dc100db2ecb125b, run 49662962427.
- R9: proposed A₂ >= 0.009885, G8 radius > 0.022975; exact rational certificates executed locally, based on the analytic layer-cake estimate. See research/R9.md.
- G1 and G8 remain open. R9 gives sufficient geodesic-length thresholds and short-kernel displacement criteria, not uniform bounds on the kernel.
- The active Lean code proves only its stated algebraic and conditional implications. The geometric, covering, harmonic and external analytic estimates are not all Lean formalized.
- R9 CI: see the exact revision's Actions run.
- Archive contains historical unreviewed sources. The R7 LaTeX note is superseded numerically by R9; do not submit it unchanged.
- Submission: seek independent expert feedback first; no preprint or journal submission has been made.

## R10 kernel audit
The very short one-point criteria of R9 are vacuous; see research/R10_KERNEL.md. R10 replaces them with sufficient paired/multiple-orbit conditions; none of the required uniform geometric assertions is proved. Exact numeric tests passed locally.

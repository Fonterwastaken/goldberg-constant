# Proof status

- A₂ = μ: unresolved; no priority or full proof claimed.
- R1–R7: historical text-source archive uploaded. PDF and some auxiliary generated files are not included; use the R7 LaTeX source.
- R8: explicit polynomial witness and normalized circumcenter argument; proposed improved bound 0.00985. Rational certificate executed locally. Geometry and cited analytic premises require further work and independent review.
- Lean: conditional theorems and witness source prepared; compilation not confirmed. First two runs failed before Lean at the checkout step; see GitHub Actions for the latest run.
- Formalizing the full analytic theorem or closing G1/G8 is a separate open task.

## CI and cutoff update

The active Lean library passed CI at revision 892227637f4f97588fd4ee34e6cf27c21146af42467cf0c842b1b6f9847e4384, including the witness and axiom audit (only standard Lean axioms). See run 49661973503. The exact numerical cutoff mu<0.0255 is derived in research/MU_CUTOFF.md using a published conformal formula and harmonic comparison; this analytic derivation is not Lean-formalized. G1/G8 remain open. No full solution is claimed.

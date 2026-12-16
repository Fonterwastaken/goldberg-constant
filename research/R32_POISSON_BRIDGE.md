# R32 — Poisson bridge from the actual analytic theorem

Mathlib v4.33.0 includes AnalyticOnNhd.circleAverage_log_norm and the harmonic Poisson integral theorem. v4.19.0 did not contain these modules. The new PoissonBridge.lean uses the newer theorem directly to derive the Poisson-Jensen identity at a marked 1-point after factoring out a finite Blaschke product. It proves modulus one of each factor on the unit circle from the audited norm identity, and then the finite-product boundary identity. The quotient factorization and its analyticity and nonvanishing are explicit premises still to be constructed for arbitrary multiplicities in Configuration; the Fourier upper bound and the pseudohyperbolic lower bound must then be connected to the same integral. The new module and updated audit are pending CI.

The upstream run 49735337013 (0bbe99a1) completed successfully, certifying all eight external statements and four previous bridge statements, including periodic mean and strip width. The main v4.19 build and its axiom audit passed at 8f5e9184, but the release gate failed. Neither result proves the conjecture. The additional R30 and R31 jobs are not yet confirmed.

Do not claim an unconditional solution or independent peer review. No new mathematical assumptions are added to the kernel and no release gate has been weakened.

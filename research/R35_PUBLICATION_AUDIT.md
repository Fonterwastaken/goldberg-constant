# R35 — arithmetic verification and remaining publication gates

Run 49739318770 explicitly logged PASS theta vs product coefficient enclosures for each of the five profiles (33 modes each). This verifies consistency of two interval computations, not an end-to-end Lean enclosure of modularLambda. Run 49737950484 passed the old active library and dependency audit; the final theorem was absent. The subsequent R34 build failed on only two reported elaboration errors in finite_zero_factorization; R35A addresses both. R35B removes the numerical logarithm premise on the lower side of the Jensen inequality: using the already verified pseudohyperbolic distance bound and Mathlib exponential Taylor estimates, the lower bound is 349m/300 for zeros with multiplicity in the normalized radius R=159688/10^6. R35C gives an infinite geometric majorant for the omitted theta2 and theta3 series. New Lean files remain pending CI; none is declared checked until actual logs are available.

## Remaining logical dependencies

1. Exact cutoff: BE Theorems 1.4–1.5 give the correct two-point characterization; MU_CUTOFF provides a rational harmonic barrier. A kernel proof still needs the representation of the harmonic measure in the domain Q3 and its comparison with the barrier.
2. Global monodromy: the R30/R33 bridge must pass the new-toolchain CI, then establish winding-to-word correspondence, hyperbolicity and the trace-length bound in the actual model.
3. Full numerical certificate soundness: R35C is the tail majorant but still must be joined to the paired integer theta sums of the existing modular definition, interval evaluation of transcendental functions and rigorous Fourier sampling/alias bounds. Arithmetic overlap of 165 intervals is not this theorem.
4. G1 variation: the smooth Beltrami construction in R26 supplies a classical candidate; the formal realization of admissible variations of a minimizer and its critical-point existence are not yet proved in Lean. No claim that these are minor syntax fixes.
5. Formal integration and publication: one Lean kernel must prove the original statement without additional hypotheses. The existing separate v4.19 and v4.33 audits do not constitute that. No external referee has reviewed the argument.

## Publication status

Bergweiler–Eremenko, Goldberg's constants (2013), arXiv:1111.2296, explicitly states the equality conjecture and proves the two-point result. Eremenko's current list https://www.math.purdue.edu/~eremenko/uns1.html still lists Goldberg's constant and its relatives (edited October 16, 2026), distinct from the separate solved Belgian Chocolate problem. This is not exhaustive priority verification. The present repository may be shared as an unverified proof candidate for technical review; do not announce a proved theorem or certified breakthrough. The release gate remains unchanged.

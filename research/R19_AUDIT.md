# R19 — publication readiness audit (2026-12-16)

R17 research CI passed at 519e285325443ed9272974ae24a7c9a5a170487969f35021ac195366ab9b3e87 (run 49684589514): G1/G8 exact arithmetic checks, library compilation, and dependency audit. The final conjecture is NOT kernel-proved. In particular R17's conditional theorem takes ReductionInputs, mu cutoff, G8 analytic exclusion, and G1AnalyticInputs. None may be substituted by an axiom or an unverified computation.

R19Stationary formalizes the real-root part of the stationary shift in R17 section 5 (subject to its own CI result). It takes the stationary quadratic equation, nonnegative A=|a|²<1, and A*k<=1 as hypotheses; it derives 0<k<1 and 1-k<=10^-6(1-A). It also includes a scalar collinearity implication. These are parts of the algebra, not the quasiconformal variation, and have not yet been connected to the analytic G1StationaryData constructor.

The workflow now has a separately labeled release step, which runs the exact final theorem gate after research build steps; its failure until the theorem exists is intentional and must not be hidden. A green research build is not sufficient. No announcement of a solved problem, external submission, or social post has been made.

Current research route: complete the analytic first-variation and modular Fourier/Jensen certificate soundness, the hyperbolic modulus reduction, and the exact two-point cutoff in the actual model. Independent human review should specifically examine the R17 first variation, finite-core area bound and interval bounds. A literature check found the original conjecture and no confirmed later solution in the sources examined; this does not establish priority.

R19Complex extends the attempted formalization to the complex stationary equation itself: collinearity and the small normalized shift follow from the equation and norm bounds. Its CI must be checked. The quasiconformal derivation of the stationary equation remains unformalized.

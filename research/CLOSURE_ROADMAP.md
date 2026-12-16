# Closure roadmap — verified R55P checkpoint

Do not count draft sources or new lemma counts as solved mathematical gates. R54 (active compilation/axiom audit, now confirmed on 56079f85 with 60 modules and 226 dependency declarations) and R55B/R55P (all 22 actual modular values, confirmed in 49778399611) are closed technical stages. The mandatory publication gate remains red. No full G or D obligation is claimed closed. Existing scripts can be used as checks but cannot establish analytic hypotheses.

| ID | Next deliverable | Acceptance criterion | Depends on |
|---|---|---|---|
| R55B | Fix point checker | PASS: 22 actual (3,1) modular inequalities and standard axiom audit in 49778399611 | R55J |
| R55C | Genuine Fourier recovery | Actual fixed-axis deck relation, R55K periodic log and reflection, two-height formula (RealFourierHeight 5/5 PASS), R55Q actual circle coefficient reconstruction, geometric summability, actual alias; R55R finite DFT/inverse bridge (sources and exact independent arithmetic, pending CI) | R55B, modular identities |
| R55D | Actual source/Poisson projection | Lift normalization, R55L actual one-sided Fourier deficits and complex two-height solution, limit at strip edge, negative moments, uniform error and actual Jensen inequality all linked | R55C |
| R56 | Exclude (3,1) | No Configuration of this profile below cutoff; actual word classification or finite-core lemma, not assumed | R55D or fully checked finite-core route |
| R57B | Short G8 verification | Actual 34 samples, 33 coefficients, eight finite boxes, true cancellation and tail bound, exclusion of (3,2) | shared R55 bridge, slit/monodromy |
| R57C | Remaining trace 14 profiles | Actual slit annulus theorem instantiation or classical proof independently accepted | modular classification |
| R58 | Minimizer | Actual existence, unequal winding prevents constant limit, local multiplicity preservation; classical published extremal theorem can be cited | original model |
| R59 | Realized disk variation | Direct first-order principal-solution expansion R59A, reflected normalization, actual marked-fibre preservation and no-descent on actual minimizer; use smooth principal-solution theorem and R59C chain-rule straightening (both new straightening lemmas PASS), connect to R59B common-weight velocity subspace and exact kernel rescaling; independent review | R58 |
| R60B | Actual G1 derivative | Either actual 34-sample route or verified original boxes plus R60B additive tail adapter (4/4 algebraic declarations PASS); prove analytic inputs and derivative <.82, then actual critical existence (<1) | shared R55 bridge |
| R60C | Exclude G1 | Apply R60B and realized R59 at actual minimizer; obtain contradictory <.82 and >.99 | R59,R60B |
| R61 | Unconditional equality | Exact original model, witness cutoff, classification, all exclusions, single pinned toolchain; Goldberg.goldberg_final with standard axioms and green publication gate | all prior mathematical gates |
| R62 | Independent review | Expert feedback on manuscript, numerical certificates and surgery, address objections; no self-review substituted | verified candidate |
| R63 | Priority and publication | Literature search and attribution completed, manuscript ready and explicit approval for submission | R62 |

Critical path: shared actual modular/Fourier bridge plus realized extremal variation. For classical review one may cite the published existence theorem and the finite-core alternative if accepted; formal proof still needs the actual dependencies. No reliable time or percentage estimate of the research tasks. Track core 0/8, analytic 0/8, integrated theorem 0/1, publication 0/2 separately. Do not treat this finer decomposition as a new denominator for overall mathematical progress.

## R55S checkpoint

[R55S Bessel projection](R55S_BESSEL_PROJECTION.md) provides a common classical proof of absolute weighted coefficient bounds using finite orthogonality and Cauchy–Schwarz, without a Wiener algebra premise. New scalar caps: R56 <2.65 versus 3.49; G8 four-box exact replay maximum 3.488124023610 versus 3.49 (retain the more robust eight-box fallback); G1 <.794 versus .8 and .99. The new G8 replay is included in mandatory arithmetic CI. Five new Lean scalar/table declarations await compilation. The previous observed SourceDeficit, ActualThetaEnvelope and ConfigurationLogLift compiler errors have targeted patches, pending new upstream CI. No full G/D gate closed: actual Bessel instantiation, actual fixed-axis coefficients and aliasing, actual finite cancellation/derivative data, minimizer and realized variation remain obligations. No acceptance criterion or final theorem changed.

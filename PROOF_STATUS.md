# R23–R24 update

The eight upstream foundation theorems passed (49688482653), and R21B arithmetic/build/dependency audit passed (49689408192; release gate failed as intended because the theorem is missing). R22 parser and annulus specialization failures corrected. R23 replaces the nonlinear differentiable-dependence invocation by an explicit compact-support Neumann/Cauchy first-variation argument and adds formal norm, finite-separation and Jensen/Fourier lemmas. See research/R23_VARIATION.md. The new modules require actual CI; the full proof is not kernel-verified, and no independent referee report exists.

# R22 update

Added a direct kernel reduction attempt for the finite five-word classification (R22Words), with a coverage proof and multiplicity bridge. The analytic existence of the word witness remains to be proved. Check actual CI. No final unconditional theorem or independent review.

# R21B update

The new round-annulus candidate removes the finite-core and Dubinin proof dependencies: three additional profiles (3,1),(4,1),(4,3) are excluded by exact modular/Jensen checks, and the five-word classification is BE Corollary 5.1. See research/round/PROOF.md. All new Python checks passed locally. R21Round conditionally assembles this route and does not prove its analytic inputs. The first R21Foundations build found one rewrite issue, corrected here. Check actual CI. No independent review or unconditional final Lean theorem.

# R21 update

R19 and R20 compiled and passed dependency audit; publication gate failed because goldberg_final is missing. R21 adds polynomial/Fourier/interval/convolution formalization attempts and an isolated audit of a newer upstream analytic library. See research/R21_AUDIT.md. No full proof or independent review.

# R20 update

The full conjecture is not kernel-verified. R20 adds a Blaschke-to-stationary algebra module, corrects the R19 parser issue, and records the independent-review readiness audit. See research/R20_REVIEW_AUDIT.md. No priority or external review confirmation.

# R19 update

R17 research CI passed: https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49684589514. R19 adds a formalization attempt for the stationary real quadratic and enforces the actual final theorem gate in CI. The gate is expected to fail until the unconditional theorem exists. See research/R19_AUDIT.md. No solved-problem announcement.

# Current proof status — R17

**Complete analytic-computational proof candidate, not independently reviewed and not fully Lean-formalized.** Do not announce the conjecture as solved or fully Lean-verified. R14D CI passed (49679854053). The R17 manuscript combines G1 and G8 with the earlier reduction. See research/R17_PROOF.md and research/FORMALIZATION_GAPS.md. The new Lean modules address elementary collision geometry and conditional assembly; the key analytic premises remain explicit. Actual build status is in Actions. The release gate requires the unconditional theorem.

## Historical notes (superseded where indicated)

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

## R11 structural update

R10 CI passed (49664912968). R11 proves a variational active-support restriction in the analytic draft and a compactness argument, plus qualitative uniform Schwarz–Pick deficit on compact regions under the existing collision/word reductions. G8 and G1 are NOT eliminated, and the analytic theorem is not fully formalized. See research/R11_STRUCTURE.md. The new Lean module covers only elementary algebraic lemmas; consult its actual CI result.

## R12 secondary minimization and symmetric subclass

A secondary minimizing counterexample in G8 must have both labels escaping; in G1 it has both labels escaping or the singleton at 0 and the repeated points antipodal. The real-symmetric subset of the latter geometry is excluded by an exact harmonic-measure lower certificate using the external 2026 Belgian Chocolate threshold theorem. The general complex case and both-escaping case remain open. The proof draft is research/R12_SYMMETRY.md; new algebraic Lean lemmas and Python certificate are subject to CI. No full solution or independent review is claimed.

## R13/R14 — Clark-measure and kernel criteria

R12 Lean CI passed (49669757153). R13 derives a quantitative Clark-measure derivative deficit from repeated-image cusp lifts, explicit target cusp height bounds, stronger one-point exclusion criteria, and a lower bound on mixed-label internal cuffs, within the previous analytic length/word reductions. Exact numerical certificates and elementary Lean lemmas are included. The necessary universal source geometry is NOT proved: R13's uniform bound and R14's full G8 elimination remain open. No full solution or independent review is claimed. See research/R13_R14_CUSPS.md and current CI.

## R14 — quantitative nondegeneration

Under previous analytic reductions, the new proof draft excludes same-label cuffs of length <=0.3 by localized quasiconformal surgery and gives a compactness gate for the doubled core, with an explicit finite bounded-length generating graph. Mixed-label cuffs were bounded in R13. The exact numerical certificate was run locally. The analytic surgery proof is not independently reviewed or Lean-formalized. The global G8 contraction and elimination remain OPEN. See research/R14_SURGERY.md.

## R14ABC — structural minimizer restrictions

R14 CI passed (49672340769). R14ABC derives Fourier rigidity in cyclic covers, an exact core critical-multiplicity count and a variational support bound (analytic draft using prior length/word gates). G8 minimizers have at least four active marked points; G1 minimizers all three, excluding the R12 singleton-nonescaping secondary-minimizer type conditionally. G8 moduli search is reduced to separated domains of at most six real coordinates. Improved Clark and critical-distance criteria are certified numerically; the conditional box aggregator is tested on synthetic records only. No global domain cover, uniform contraction, or full elimination is proved. See research/R14ABC_STRUCTURE.md. New Lean lemmas are elementary arithmetic/combinatorial implications only; see actual CI status.

## R14D — global (3,2) exclusion candidate

R14ABC CI passed (49675756551). R14D bypasses the unresolved moduli/Clark route via the modular Fourier expansion, zero moments and Poisson–Jensen. The candidate proof excludes all (3,2) profiles at radius <=51/2000; compactness gives strict infimum. The two exact numerical checks ran locally, including all 64 closed parameter intervals. See research/R14D_G8_JENSEN.md and the source archive research/g8-jensen-certificate.zip. No independent review or full analytic Lean proof. Under the earlier analytic reduction and cutoff, only G1 remains; R14D's Lean lemmas are explicitly conditional on the analytic exclusion. Consult CI for actual build status.

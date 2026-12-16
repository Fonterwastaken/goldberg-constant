## G11C–G13 update — 2026-12-16

- [Critical-scale rigidity and exact finite-radius subclasses](research/PROBLEM_1B_CRITICAL.md): paper arguments, dependent on the sharp analytic rigidity theorem where indicated.
- [Local factorization and quadratic Lean proofs](Goldberg/Problem1bCritical.lean): eight theorem dependency reports passed in [run 49741864620](https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49741864620).
- [Expanded radius/scalar CI](https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49741198448): 21 theorem reports passed, including conditional sharp-limit reduction.
- [Exact release targets](Goldberg/Problem1bReleaseTargets.lean) and [fail-closed release test](research/check_problem1b_release.sh): final proofs are not yet present.
- [Prepublication audit](research/PROBLEM_1B_PREPUBLICATION.md): 29 distinct verified theorem reports, remaining obligations, and independent-review criteria.

The full sharp asymptotic and rigidity statements are **not yet kernel-certified**. Do not equate the green component CI with publication clearance.

# Historical problem 1b — verified unboundedness and sharp research candidate

**Unboundedness of the derivative in the 2015 formulation is kernel-checked.** This is a separate result, not a proof of A₂.

- [Formal proof (Lean 4.19.0 / Mathlib)](Goldberg/Problem1b.lean)
- [Proof and source caveat](research/PROBLEM_1B.md)
- [Analytic extensions](research/PROBLEM_1B_EXTENSIONS.md)
- [Sharp asymptotic and rigidity: analytic proof proposed for review](research/PROBLEM_1B_SHARP.md)
- [Scalar formalization](Goldberg/Problem1bSharp.lean), [radius reduction](Goldberg/Problem1bRadius.lean), and [elementary analytic bridge](Goldberg/Problem1bAnalytic.lean)
- [Pinned upstream modular bridge](research/upstream/Problem1bModular.lean) (separate Lean 4.33.0 toolchain)
- [Formalization ledger and outstanding obligations](research/PROBLEM_1B_FORMALIZATION.md)

The proposed sharp result is lim (1−r) log M(r)=π², with universal bulk and boundary-layer profiles. The revised manuscript avoids the theta product in its main proof and obtains a stronger phase gap π²/9 away from the pole at −1, by modular parity. These are analytic arguments awaiting independent review. The full radius theorem still has explicit UpperInput and LowerInput hypotheses; no unconditional Lean proof of this limit or rigidity is claimed.

CI evidence, checked 2026-12-16:
- [Eight historical theorems: successful exact-revision CI](https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49735626495).
- [Seven scalar theorems compiled and dependency-audited; overall run failed in the radius module](https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49738658206).
- [Revised scalar/radius build: last observed in progress](https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49741198448).
- [Elementary and upstream modular bridges: last observed in progress](https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49741347583).

Nehari's 1947 modular growth and subordination are classical ingredients, not claims of novelty. The source retrieved on 2026-12-16 is inconsistent between rendered 2015 page and parsed 2026 text. Scientific priority and current open status are not confirmed. No claim is made that the independent A₂ conjecture is solved.

---

# Goldberg constant A₂ — research candidate

The R17 manuscript is a **candidate** proof of A₂ = μ. It has not been independently reviewed or fully formalized in Lean. Do not claim a solved problem or scientific priority based on conditional CI.

- [Combined candidate proof](research/R17_PROOF.md)
- [Remaining formalization obligations](research/FORMALIZATION_GAPS.md)
- R14D CI passed. R17 CI includes exact coefficient regeneration and derivative certificate. See actual Actions results.
- Publication gate: `bash research/lean_release_gate.sh` requires the exact unconditional theorem and only standard Lean dependencies. It cannot pass until that theorem exists.

## Historical notes

# Goldberg constant A₂ — research in progress

This repository studies the conjecture A₂ = μ. **It is not solved here.** G1 and G8 remain unresolved.

- Active Lean 4 / Mathlib v4.19.0 modules contain explicit conditional reductions, arithmetic lemmas and a kernel-checked polynomial witness proving nonemptiness.
- Historical research notes and scripts R1–R7 are under archive/. They are unreviewed and may include errors; the LaTeX source of the R7 note is included.
- R8 proposes a sharper lower bound A₂ ≥ 0.00985, conditional on the geometric proof and classical analytic inputs. See research/R8.md and research/check_r8.py.
- A successful Lean build is not equivalent to a solution of the conjecture. See PROOF_STATUS.md.

Run the arithmetic scripts with Python 3 and the Lean project with `lake build`. Consult the Actions logs for actual compilation status. The first run failed at checkout before Lean could start; the workflow now checks out main explicitly and verifies the revision.

- Exact upper cutoff: mu < 0.0255, using the published conformal representation, a harmonic barrier and exact rational certificates. See research/MU_CUTOFF.md.
- Lean CI and dependency audit passed at revision 892227637f4f97588fd4ee34e6cf27c21146af42467cf0c842b1b6f9847e4384: https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49661973503. This certifies the active Lean statements at that revision, not the conjecture.

## R9 update

The R8 cutoff CI passed. R9 proposes A₂ ≥ 0.009885 using a layer-cake bound, and gives quantitative sufficient criteria for excluding G1 and G8 via kernel displacement. Neither residual case is closed. See research/R9.md, research/check_layercake.py and PROOF_STATUS.md. Review/publication steps: research/PUBLICATION_PLAN.md.

## R11 structural update

See research/R11_STRUCTURE.md for a boundary-escape/active-support theorem, compactness, and a qualitative Schwarz–Pick deficit. No full solution is claimed. R10 CI passed; R11 adds algebraic formalizations only.

## R12 update

Secondary minimizers and the exact real-symmetric G1 exclusion are in research/R12_SYMMETRY.md. This uses the published-as-preprint Belgian Chocolate disk threshold theorem as an external input. The full G1 and G8 cases remain open.

## R13/R14 update

The R12 build passed. See research/R13_R14_CUSPS.md for a Clark-measure contraction formula, certified cusp-pair and kernel exclusion thresholds, and a quantitative mixed-label cuff lower bound. R13 uniform contraction and R14 full G8 elimination remain open.

## R14 nondegeneration update

See research/R14_SURGERY.md for the same-label cuff length >0.3 result (conditional on the prior analytic reductions), quantitative quasiconformal surgery, and compactness gate. Full G8 elimination remains open; no unconditional proof is claimed.

## R14ABC update

See research/R14ABC_STRUCTURE.md for cyclic-strip Fourier rigidity, core critical counts, variational support restriction, a six-real-coordinate minimizer search reduction, improved Clark bounds and critical-distance exclusions. R14 CI passed. The new exact box checker needs independently certified geometric input; its examples are synthetic. G8 and G1 remain open.

## R14D update

Candidate global G8 exclusion (all (3,2) multiplicities) by modular Fourier and Poisson–Jensen: see research/R14D_G8_JENSEN.md. Exact standard-library source archive: research/g8-jensen-certificate.zip. Reproduce by extracting and running cert_modular_exact.py then check_jensen.py. This bypasses the unfinished Clark/moduli search. G1 and the full conjecture remain unresolved; no independent review or full analytic Lean formalization.

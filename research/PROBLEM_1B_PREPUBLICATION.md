# 1b pre-publication audit — 2026-12-16

## Proposed article

**Sharp boundary asymptotics and rigidity for a derivative extremal problem of Goldberg type**

The historical unrestricted derivative question has an elementary negative answer (no finite maximum). The research manuscript's potentially substantive contribution is the constrained supremum's sharp logarithmic asymptotic and the associated rigidity at three spatial scales. Do not frame the article as a solution of A₂ or a newly settled currently open historical problem.

## Proof map

- Historical problem and compactness/degeneration: PROBLEM_1B.md.
- Inner scaling and initial growth results: PROBLEM_1B_EXTENSIONS.md.
- Sharp coefficient π², upper and lower bounds, bulk and boundary-layer profiles: PROBLEM_1B_SHARP.md.
- Intermediate-scale critical point and critical value, endpoint derivatives, real-symmetric class, exact quadratic and double-point extremal cases: PROBLEM_1B_CRITICAL.md.
- Exact proposed final statement types: Goldberg/Problem1bReleaseTargets.lean. These definitions are not themselves theorems; their compilation has not yet been checked.
- Fail-closed release test: bash research/check_problem1b_release.sh. It requires the actual unconditional final theorems at the exact types and audits kernel dependencies. It cannot pass now, since Goldberg/Problem1bFinal.lean is missing.

## Observed CI certificates

- https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49741198448 (revision 5ba3fc90d79c917c23c5b8ea815348b4c47f5fc578043b261af4f61683af5b2a): successful; 8 historical, 9 scalar and 4 constrained-radius theorem dependency reports, all standard axioms only. Includes the actual radial majorant limit and a conditional sharp-limit reduction. Does NOT discharge UpperInput or LowerInput.
- https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49741864620 (revision ad69b1a87662afb9c6fb39c76d14b09d9ffe1c85ce3021a8b755a6b130c39adc): successful; 8 additional exact local/critical/quadratic lemmas with standard axioms only. Includes simple-zero factorization in the actual class, exponential-factor derivative, order two at coincident roots, sharp quadratic inequality and equality geometry. Does NOT prove the critical-scale convergence theorem.
- Total distinct observed reports in these two builds: 29, not 29 final asymptotic theorems.
- https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49742216781: rerun following correction of NNReal notation in the analytic contraction bridge. At last observation the elementary and external modular jobs were running. No success is recorded for them.
- No local Lean executable was available in the working environment. Verification relied on observed exact-revision GitHub Actions logs.

## Main bottleneck

The verified external library will1491/no-wandering-domains (pinned revision 0a6497b0cc9ed39a6a705bf013449635894b56d0) contains modular covering and sphere Montel infrastructure. Its toolchain differs from the original repository (4.33 versus 4.19); no incompatible olean imports are permitted. An isolated bridge is present under research/upstream. The exact cyclic subordination, global growth/phase and cusp asymptotic estimates for B, and transfer into the actual counted-multiplicity model still require kernel-checked proofs. Then the upper/lower quantified estimates and the actual sequence rigidity statements must be proved, not assumed.

An alternative proof of cyclic subordination avoids formalizing the punctured-disk fundamental group. Pull back 1−f by q=exp(πiτ) to the simply connected upper half-plane and use the universal covering lift there, with base point chosen to agree with the local inverse of the analytic cusp function near q=0. Taking the nome of this lift yields a bounded holomorphic function W(τ). On a sufficiently high half-plane it agrees with the local cusp inverse composed with f(q(τ)), first locally by uniqueness of the inverse and then throughout that half-plane by the identity theorem. It is consequently 2-periodic there; the identity theorem extends the periodicity to the whole half-plane. Descend to the punctured disk using local logarithms and extend at zero by the local inverse. This is a paper-level route for the missing Lean bridge, not an implemented final proof.

## Independent review questions

1. Confirm the cyclic-cover lifting and uniform cusp expansion, including tangential approaches.
2. Check exact root counts of the perturbed lower family, compact convergence and all multiplicity conditions.
3. Check the diameter-disk upper estimate, limiting auxiliary parameters and uniform quantification over the entire class.
4. Check the Schwarz equality and phase-gap arguments for bulk and boundary rigidity, and the critical-scale corollary.
5. Check the double-point subclass against the exact assumptions of Bergweiler–Eremenko Theorem 6.1 and ensure the polynomial equality case is not represented as a global finite-radius maximum.
6. Search prior literature on derivative extremal problems for classes with prescribed numbers of zeros and 1-points, including Hurwitz–Nehari and bounded valence problems. Confirm novelty before a priority statement.

## Source and novelty

Eremenko's goldconst.pdf yielded the rendered first page dated April 4, 2015 with 1b and a parsed version dated October 16, 2026 without it; the difference is unresolved. The 2013 Bergweiler–Eremenko paper, p. 21 of the author manuscript, Theorem 6.1, supplies classical subordination in the two-point unequal-multiplicity subclass. Nehari (1947) supplies classical modular growth/subordination. These are not new claims. A targeted web search with 30-day and 2-day filters did not identify an exact matching recent work on the constrained derivative supremum; neither indexing completeness nor scientific priority is established.

No independent reviewer has supplied an assessment. No email, announcement, journal submission or arXiv submission has been sent. Publication clearance is NOT granted. The exact general finite-radius maximizer remains unresolved and should not be claimed as part of the article.

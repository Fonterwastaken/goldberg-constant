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


## G12 continuation: observed certificates and remaining blockers

The previous CI status above is superseded by these observed runs on 2026-12-16:

- Run 49742719888, revision a753102f124dceae0f3538f5f309824df6a1fc8dd74e37bb6ab3abf30589ba4b: elementary job succeeded; all five contraction/perturbation lemmas have only standard dependencies. The modular job failed; its errors were repaired in revision 12bbc7f996dfa686aa984184becc37a96c76aa0c8e728005f930a8decdf9400f. Rerun 49744459796 was in progress at the last observation.
- Run 49744341426, revision 3b3d65624a8c00cd4c49d675b003fc036d615173cc45d3b5ebf41cd6c33ac5a7: all three Harnack theorems compiled and passed the dependency audit. Goldberg/Problem1bHarnack.lean proves Harnack directly for a holomorphic map of a disk into the right half-plane using Mathlib Schwarz, with its exact constant.
- Run 49744624860, revision 3c099e124b19567151f1042d3b14377bd671f4a4e07ee8f5a288beea0a57ba42: four theorems (order_one_deriv_ne, order_two_deriv_zero, ordered_one_points, outer_one_point_escapes) emitted only standard axioms. The job failed because two converse lemmas did not elaborate; the errors were patched at 1b3f205d7014518219ef55fded1e093f9e1f8a6d4a2b96cfb23a573a8ded535f. Run 49745201956 was queued at the last observation. Do not describe the whole multiplicity module as green yet.
- Thus 37 distinct theorems have confirmed green jobs, plus four independently reported standard-axiom statements in a failed build. This count includes conditional implications and local lemmas, not the three final asymptotic statements.
- Goldberg/Problem1bPortable.lean and Goldberg/Problem1bModelEquiv.lean implement a common local-factorization model and an equivalence with the existing counted class and actual supremum. This avoids mixing incompatible olean files. research/upstream/Problem1bNomeDescent.lean implements holomorphic descent of a 2-periodic upper-half-plane function with zero cusp limit using Mathlib's cuspFunction API. Run 49745135421 was queued; no successful compilation claimed for these new modules. The periodicity of the lift itself must still be proved.

The latest source check again confirmed the discrepancy between the rendered 2015 first page and the parsed October 2026 version of goldconst.pdf. The paper must be framed as a derivative problem of Goldberg type, not a purported solution of the current A₂ conjecture or a verified currently open 1b. Searches did not find an exact matching prior sharp-asymptotic theorem; this is not an exhaustive novelty certificate.

### Release gate remains closed

The exact statements SharpLimit, Rigidity and CriticalRigidity are specified in Problem1bReleaseTargets.lean. Problem1bFinal.lean is still absent at this checkpoint. The full uniform analytic upper and lower estimates have not been proved by the kernel on the actual model; nor has the actual convergence of all extreme sequences. A passed conditional reduction cannot replace them. The current mathematical manuscript is suitable for requesting focused criticism, not for announcing a fully formalized breakthrough. No external email or submission was sent. The finite-radius general extremizer classification is not claimed.


## G12 integration checkpoint: 16 December 2026

Observed successful exact-revision CI:
- 49745201956: all six counted-multiplicity lemmas, including derivative_nonzero_order_one and simple_admissible_counted, now pass with only propext, Classical.choice, Quot.sound.
- 49744459796: both elementary and modular jobs pass. The six project-specific modular statements (goldberg_cyclicB_holomorphic, goldberg_cyclicB_deriv_zero, goldberg_cyclicB_nonzero, goldberg_cyclicB_one_iff, goldberg_cusp_inversion, goldberg_lambda_cusp_norm_bounds) and the six upstream infrastructure reports have standard dependencies only.
- 49748344459: all three integrated actual-class statements in Problem1bDegeneration.lean pass. In particular exact_local_escape uses the actual CountedAdmissible class and the verified contraction lemma to prove one simple point inside and one simple point outside a fixed radius when the reciprocal factor and its derivative are sufficiently small. The analytic passage from unbounded derivatives to these smallness hypotheses remains separate.
- 49748185747: the v4.19 verify job passed all seven portable model / model equivalence reports. The v4.33 job was queued at the last observation; do not mark the entire workflow successful yet.
- 49748592616: newly added periodic lift workflow, queued at the last observation. This tests identity-theorem propagation of a local nome match to global periodicity. The matching of the prescribed global universal lift with the local cusp inverse must still be established.

Cumulative distinct project-specific reports with confirmed successful jobs: 59 (37 previous + 6 counted-multiplicity + 6 concrete modular + 3 degeneration + 7 model reports). The separate six upstream infrastructure reports are not included. Several of the project reports are conditional or elementary support theorems; no assertion of a fully certified sharp-limit or rigidity theorem follows from this number.

New source modules:
- Goldberg/Problem1bDegeneration.lean: reciprocalFactor, exact_local_escape, radius_witness_of_simple.
- research/upstream/Problem1bPeriodicLift.lean: nome period and local-to-global periodicity via the analytic identity theorem.
- Patched Goldberg/Problem1bModelEquiv.lean and research/upstream/Problem1bNomeDescent.lean after reading actual compiler errors.

The manuscript for review may use the classical Jacobi product bound and phase gap (π²−8), which suffice for the sharp limit and all three profiles, instead of the stronger modular-reduction phase-cusp classification. This makes the paper shorter without weakening those conclusions. For final Lean certification either prove the product identity linking the series B in Problem1bReleaseTargets.lean to the actual verified modular cusp function, or formalize the equivalent concrete modular target and prove their equivalence; do not silently substitute an arbitrary function for B.

Source verification: the original list was checked again in both screenshot and parsed text, with the same discrepancy (2015 rendered problem 1b vs 2026 parsed list). The printed Bergweiler–Eremenko §6 theorem 6.1 was checked for the double-point subclass. This validates the use of its stated subordination theorem, not any priority claim for the new restricted extremum.

Release status: NOT READY. The exact final file and unconditional sharp_final, rigidity_final, critical_final are not established. Independent review, priority search and formal integration are distinct requirements. No external message or submission was sent.


## G12 continuation: actual centered subordination and cusp growth

- Run 49748185747 now passes both jobs. The three nome descent statements in the newer toolchain are verified with standard axioms only. The cumulative project-specific count is 62, counting the portable model only once.
- Problem1bPeriodicLift.lean: the previous run 49748592616 failed on unfolding upper-half-plane membership. Patched in revision 2d5791fd8674a32e3a47365565f7a733b2e57ec7a9123a716e27ddb9d53db343. It is now tested as part of the actual subordination build.
- Problem1bSubordination.lean implements the complete centered-disk subordination argument using the actual goldbergCyclicB, its local inverse at zero, convex universal covering lift, clopen matching of the local inverse with the global lift on a high half-plane, analytic continuation of periodicity, and the verified nome descent. This avoids an unformalized peripheral fundamental group computation. The first run was cancelled during dependency setup; the isolated rerun 49751496635 was in progress at last observation. Do not treat this implementation as a verified theorem until its own exact-revision CI passes.
- Problem1bCuspGrowth.lean implements the uniform two-sided logarithmic cusp bounds and the epsilon-form radial coefficient y log |B(-exp(-πy))| → π using the actual verified lambda cusp estimates. This is not the global radial upper estimate at arbitrary q. CI 49751503370 was queued.
- Problem1bDegeneration.lean adds circle_smallness_escape, connecting one circle's reciprocal-factor smallness to exact degeneration via the maximum modulus principle and Cauchy's derivative estimate. The updated audit is in revision 2b02903e81c750f3d3ceb652fa86ec21913deb19f9c1edb518fda341c140e970; compilation of this added theorem is not yet confirmed.
- Fixed workflow group collisions between periodic, subordination and cusp growth jobs.

The analytical final targets are unchanged. Remaining P0 obligations include global normal-family degeneration on the actual class, actual subordination CI and disk recentering, arbitrary-q modular growth bound and phase gap (including the equality of the series and modular definitions or an explicit equivalent-target theorem), complete lower-family membership and uniform upper/lower estimates, and the full sequence convergence/critical rigidity assembly in one compatible Lean toolchain. The existing release gate remains closed; no unconditional sharp_final, rigidity_final or critical_final is claimed. Independent review and correspondence have been deferred at the user's request.


## G12 modular checkpoint, continuation

Observed successful CI after the preceding checkpoint:
- 49748185747: both toolchain jobs now succeeded, including the actual holomorphic periodic nome descent. The portable model is shared across the two toolchains.
- 49751734392: the extended actual-class degeneration bridge is green, including circle_smallness_escape, which derives the exact root count from smallness on a larger circle.
- 49755861426: all three periodic-lift theorems (nome_period, periodic_of_high, periodic_of_local_nome) compiled; the logs report only propext, Classical.choice, Quot.sound. The previously reported namespace error was corrected. This proves propagation of a local nome match, not yet existence of the matching lift for every centered function.
- The previous concrete cusp growth and cyclic subordination runs (49751503370, 49751496635) failed, and the reported arithmetic/namespace errors were patched. Subordination rerun 49755868928 was in progress at the last observation. Cusp job 49756969858 was cancelled. Global growth job 49756454796 was requeued. No success claim for either new growth module is made.

New proof note PROBLEM_1B_MODULAR_HEIGHT.md gives a shorter analytic path: the invariant height H(u)=max(|log|u||, |log|1-u||, |log|u|-log|1-u||) is invariant under the S and T transformations. Reduction to the ordinary fundamental domain proves the global leading coefficient pi² with an additive constant. A phase gap of pi²/4 away from -1 suffices for rigidity, with no parity-coset enumeration. A first-order quantitative complex-log bound proves the uniform tangential cusp growth log|B(Q(T))|=(pi²/2) Re T+O(1) as Re T→∞, sufficient for the two-root lower construction. These mathematical arguments use the actual modular function; they do not prove the final Lean statements on their own.

New formal sources:
- research/upstream/Problem1bGlobalGrowth.lean, concrete SL2Z-invariant height and global q bound.
- research/upstream/Problem1bCuspGrowth.lean, uniform Cayley cusp growth.
- .github/workflows/problem-1b-modular-checkpoint.yml, a single pinned build of the expensive upstream dependency tree, followed by separate compiler and axiom checks for all independent modules. Run 49757332349 was queued at the last observation.

Release remains CLOSED: Problem1bFinal.lean and all three unconditional final targets are absent. Normal-family degeneration still requires the global subsequence argument; the lower construction still requires formal assembly and root exclusion; the exact equality of the series B in the old target with the concrete modular cusp must be proved or a transparently equivalent target adopted and audited. Independent expert review and priority checking are deferred at the user's request; no external messages were sent.


## G12 continuation: uniform global degeneration by Schottky

A shorter analytic proof is supplied in [PROBLEM_1B_GLOBAL_DEGENERATION.md](PROBLEM_1B_GLOBAL_DEGENERATION.md). It proves uniform smallness of the actual reciprocal factor on each fixed subdisk for sufficiently large derivative, avoiding classification of spherical limits with moving punctures. Its finite-circle argument uses only Schottky on connected neighborhoods, Cauchy's derivative bound, the maximum principle, and the fact that the entire 1-fibre contains at most two points.

New source modules are Problem1bSchottky.lean, Problem1bSchottkyPropagation.lean and Problem1bGlobalDegeneration.lean under research/upstream/. The last contains goldberg_global_reciprocal_smallness, with explicit holomorphic inputs f,g, full 1-fibre exhaustion and f*g=z. This theorem has been implemented, not yet kernel-certified. It must be integrated with the verified factorization/contraction modules in a common toolchain. The paper proof yields the derivative-divergent degeneration needed for the sharp limit; attainment and the reverse direction of the earlier degeneration equivalence remain separate.

The actual subordination run 49755868928 failed with implicit-argument errors in the local inverse, chart-match and q-parameter calls. These were patched in f76e210cdf4e6c23fb156f76dce694413f6380c43077956e41881748b81c2852. The consolidated workflow now compiles the new three-module degeneration chain and caches the pinned upstream build. Exact-revision run 49759035859 (787743d45d801a27d47b567b096ee87a0bc4008cb444e7e6a1f69f35041f66e0) was queued at the last observation. Do not report the new modular or degeneration statements as verified until logs confirm their successful compilation and standard axiom dependencies.

The release gate remains closed: no unconditional sharp_final, rigidity_final or critical_final is established. Independent review, correspondence and priority checks remain deferred.


## G12 one-toolchain upper assembly and exact lower-profile checkpoint

Confirmed on 2026-12-16:
- Run 49758275461 passed actual cyclic subordination; goldberg_centered_subordination has only standard axioms.
- Run 49759035859, revision 787743d45d801a27d47b567b096ee87a0bc4008cb444e7e6a1f69f35041f66e0, compiled the entire concrete cusp-growth module, including goldberg_uniform_cayley_log_growth. All eight printed cusp-growth statements have standard dependencies. The same run failed in global growth and Schottky, so the subsequent propagation/global-degeneration imports were unavailable. Do not equate the green component logs with a green overall run.
- Run 49773871375 confirmed all earlier global-growth errors except the SL2Z generator namespace had been removed; upperHeight_fd_bound and goldberg_height_distortion printed only standard dependencies. Fixed the remaining namespace in 966dc1c0116d6ada4c2abf57c1fafe074af7fc49345ba170ed5e0f49cb1ec1c1 (the pinned source declares SpecialLinearGroup.SL2Z_generators in the root namespace). This patch is unverified.
- Patched both Schottky compiler errors in 46cb6349206d74d2a6ca2d53d6b6dc648f4bca2cb1ebae4bae9f5d435f331c4e.

New actual-class integration:
- Problem1bActualClass.lean ports the counted multiplicity, simple-zero factorization and contraction bridge into the same v4.33 toolchain, and implements admissible_global_smallness, admissible_global_escape and radius_values_bounded.
- Problem1bDiameterBound.lean implements explicit diameter-disk geometry and the centered log bound using actual subordination and global modular growth.
- Problem1bUpperActual.lean implements upper_actual and supremum_upper_actual for the shared exact counted class. There is no UpperInput premise in those declarations; they depend on the imported global estimates. They are unverified source, not a completed kernel proof.
- Problem1bLowerProfile.lean, Problem1bStableZero.lean and Problem1bLowerGeometry.lean implement the concrete lower profile, simple-root stability via Banach, and outer-radius control even for nonreal roots.
- PROBLEM_1B_LOWER_EXACT.md gives the exact analytic global two-root argument and numerical sanity checks with fixed v=.98, η=.01. Numerical residuals are not root-count certificates.

CI now saves the pinned upstream dependency artifacts before running project proof checks and includes the new modules. The release gate is still CLOSED. The lower-family membership assembly, final two-sided limit on the actual class, and all final rigidity statements are not yet kernel-verified; the file Goldberg/Problem1bFinal.lean is still absent. Independent review and priority checking remain deferred as requested. No external message or submission was sent.


## G13: leading-constant assembly, actual compiler reports

Verified new results:
- 49775432115 (966dc1c0116d6ada4c2abf57c1fafe074af7fc49345ba170ed5e0f49cb1ec1c1) passed global modular growth, including the actual B bound.
- 49775837482 (17773336201a2f4fcdc2ef0d40445fe5adbc55dee2980d162e2e528eaeeda2bb) compiled Schottky, compact propagation and the three-circle global reciprocal-smallness theorem. Overall failure was caused by downstream compiler errors, not those results.
- 49782669331 (cdd1a7ecca1710cd8d50eea36c6e21ca1ad461f56af909788b7f32a36545bd28) recompiled the portable model, contraction and Harnack lemmas on v4.33, along with all global modular/Schottky modules. The actual class, diameter and lower profile modules still failed. The same logs confirm standard dependencies for the centered log bound, simple-root membership, J_nonzero, J_uniform_growth and unique_simple_zero_of_estimates. Do not treat the whole run as a success.
- Compiler-reported errors in those four modules were patched, including pointwise function arithmetic, the sign of a linear combination in the diameter coordinate, the exact fractional-linear denominators, principal-log coercion, and a positive-product inequality in zero stability. These patches are not yet certified.

New files:
- research/upstream/Problem1bLowerActual.lean: attempts the complete inner and outer root counting, uniform compact convergence and exact counted membership for the concrete modular lower family.
- research/upstream/Problem1bSharpFinal.lean: contains lower_actual and sharp_final on Goldberg1bPortable.SharpLimit, with no UpperInput/LowerInput assumptions. This is a proof script awaiting successful compilation, not a certificate. The v4.19 equivalence of the portable supremum with the original supremum has previously been checked.
- research/check_problem1b_lower_numeric.py: executed locally at 55 decimal digits before committing, reproducing the six numerical values and the fixed-parameter coefficient 9.575490189936895731993223. All six computed outer roots were within the specified radius. These are numerical sanity checks, not interval certificates or proof of root exhaustion.

Full modular audit exact revision 3e1cb83d752ca9b28daafb0b4c659b9488e57252891a5b378aa6a5e652c592f5, run 49783675756, was pending at the last observation. The preceding run 49783054023 was in progress on an older revision. Neither is counted as a pass.

The final release gate remains unchanged and CLOSED. In particular:
1. The entire unconditional leading-constant script has not yet been accepted by Lean.
2. The exact original release statements Goldberg1bRelease.rigidity_final and critical_final remain unproved in Lean.
3. Boundary rigidity requires a strict off-cusp growth gap and the equality of the series-defined B with the concrete modular B, or a formally equivalent reformulation of the release target.
4. Independent review and priority verification remain deferred at the author's request. No announcement or correspondence sent.


## G14: actual-class degeneracy and diameter certificate; remaining final build

- Run 49783675756 compiled the full v4.33 chain through Problem1bActualClass, including all nine audited statements on the actual class, and Problem1bStableZero. Only the downstream diameter and lower-profile modules failed.
- Run 49786102196 reconfirmed all of these successful modules. It additionally printed only [propext, Classical.choice, Quot.sound] for goldberg_diameter_log_bound, J_one_iff and J_radial_lower. The diameter file had a doc-comment/set_option syntax error, so the module did not emit a usable olean. The proof declaration itself printed standard dependencies. This is not a successful full build.
- The diameter syntax error was corrected in 2e7cd80c3de634e63238137bbf9db0ebacef7153085a763d97a2ce33f6bfe7b1. The two remaining lower-profile derivative elaboration errors were patched in cb1969d2e496793e8244bc9d391e06212d9bbfa40330aaa68d3590c0225d3cec using explicit function-level Mathlib derivative declarations. These fixes await compilation.
- The exact leading-limit script already exists in Problem1bSharpFinal.lean, with no UpperInput/LowerInput premise. Problem1bOrderRelease.lean now supplies the exact current Mathlib analytic-order model, equivalence of the two models and the direct theorem sharp_final on that model. It must still compile with the actual dependencies.
- Problem1bRigidityCore.lean implements divergence of the derivative and logarithm, escape of the two ordered roots, and the outer-radius saturation ratio. Problem1bPhaseStrip.lean implements a strict off-pole modular growth gap using SL2Z reduction. See PROBLEM_1B_RIGIDITY_REDUCTION.md for the mathematical argument. The new statements are unverified source.
- Run 49786664515 was in progress on the older revision 07184d1624e92c3613a648937bc77c43f9cb939a717fec7d44a5d740cdfb7e23. Latest workflow trigger 88204b48f1808348a7984312334b9e0e2526eabd831e465313e0f9ccfab7bd4d includes both latest fixes. The full sharp, order-equivalence, and rigidity audit is not marked successful.

Release gate CLOSED. The leading-constant theorem still requires a successful end-to-end kernel check. The full inner, bulk, boundary and critical rigidity statements remain to be formalized; the original series/modular equality is not established in Lean. No independent review, priority claim, external correspondence or announcement was made.


## G15: both unconditional sharp bounds are kernel-certified

Run 49790316117, exact revision 151eeba719f00a539b46980af5eee378d4542adb3644ab1eaaa4d38d04ed59fb, successfully compiled the common-toolchain actual counted class, global modular and Schottky estimates, diameter geometry, full sharp upper estimate, lower profile and geometry, and the complete lower-family membership module. In particular these four declarations printed exactly [propext, Classical.choice, Quot.sound]:

- Goldberg1bPortable.upper_actual
- Goldberg1bPortable.supremum_upper_actual
- Goldberg1bLower.lower_eventually_admissible
- Goldberg1bPortable.lower_actual

The last declaration compiled in the otherwise failing Problem1bSharpFinal file. The sole reported error in sharp_final was the use of M r versus sSup (Values r) in the final linarith call. The actual lower bound and upper bound already have standard dependencies. Fixed by explicitly changing the multiplied log inequality to M r in e6920fd71225782cb4e1c209e00a12c9c30af5b13ec35e7b09b3f0df28b2692c. This specific final declaration still awaits kernel confirmation. RigidityCore had ambiguous Filter.tendsto_atTop names; patched all affected modules.

New bulk proof modules: Problem1bBulkUnique (finite-test uniqueness via Schwarz–Pick), Problem1bBulkInputs (actual logarithmic factors and ray envelope), Problem1bBulkConvergence (Montel plus uniqueness of all subsequential limits). These are proof scripts, not verified declarations yet. PROBLEM_1B_REMAINING_EXACT.md gives the exact remaining mathematical argument including the moving-point Schwarz–Pick estimate, critical-point assembly, and the Jacobi theta ratio to series bridge. The latter still requires a genuine formal proof or an explicitly equivalent formulation of the release contract, not a silent substitution.

New full workflow trigger: 86de292d0580184c2d42431b8ee2c504ba65033cad348c8e327ea33400ab4904. The original full release gate remains CLOSED until the three exact final declarations and dependencies compile. No external submission, independent review or novelty determination made.


## G16: exact analytic-order leading limit certified; extended release still closed

Run 49791661359 (86de292d0580184c2d42431b8ee2c504ba65033cad348c8e327ea33400ab4904) successfully compiled Problem1bSharpFinal including Goldberg1bPortable.sharp_final. Run 49810375137 (3e69d280d0c6c51e5cf6ef17ec384a326e2b09135df9738fd0c057630657bff3) successfully compiled Problem1bSharpFinal, Problem1bOrderRelease and Problem1bRigidityCore. In the actual logs:
- Goldberg1bPortable.sharp_final depends on [propext, Classical.choice, Quot.sound].
- Goldberg1bOrderRelease.sharp_final depends on [propext, Classical.choice, Quot.sound].
- Goldberg1bPortable.extreme_delta_ratio depends on [propext, Classical.choice, Quot.sound].

The exact analytic-order model, all equivalences of the radius classes and their derivative suprema, and the original leading asymptotic on this model are now kernel-certified in the common v4.33 toolchain. This is not a green full extended release job: the inner and bulk modules still had compilation errors in that run. Patched the observed inner errors in 5824eb29716a8e8000c2c595ff0987858ec4ef7acf9577751fc285996196e6be, and bulk uniqueness errors in 33752370c90aa40afbb401c7e185872b9b739f75ba971835f099f410e507b0ab. The old v4.19 release script still requires the three original final declarations; it has not been bypassed.

New Lean scripts for the remaining extended theorem:
- Problem1bPhaseNome: off-pole estimate in q coordinates and nonpole sequences.
- Problem1bMovingSchwarz: actual disk-factor Schwarz–Pick, radial deficit and moving-point phase control.
- Problem1bBoundaryCoordinates: actual diameter subordination and inverse coordinate, including the exact formula at the moving boundary scale.
- Problem1bCriticalCore: exact critical equation, localization on every fixed physical disk, and scaled identity.
- Problem1bCriticalScale: locally uniform exponent and scaled profile, with compact composition lemma.
- Problem1bCriticalZeros: compact zero exhaustion, selected critical point, simplicity and critical value.
- Problem1bSeriesRearrange: absolute convergence and rearrangement of the exact double series. This does not yet prove the Jacobi theta product ratio or equality between B_series and B_concrete.

These new scripts are not yet certified. They are included in the workflow at revision 0580b999ffd4966f1b9070a36570dd1db41fe61384710a431555fc14ab049f47. Remaining mathematical integration: derive boundary selection of the actual sequence of subordination maps from the bulk limit, prove boundary profile and outer derivative convergence, finish the classical theta product bridge, and transfer all rigidity conclusions to the exact original release types. Then compile the complete exact release gate. No independent review, priority claim, external announcement or submission has been made.


## G17: full inner profile certified; actual boundary and original release assembly written

Run 49814023433 (62bc347525d6c811c913a2942f3204c7454a6b1081a726bc2395257e6b3e0f3b) successfully compiled Problem1bInnerRigidity, Problem1bBulkUnique and Problem1bPhaseNome in addition to the complete leading-limit and analytic-order chain. It printed 118 standard-axiom audit reports (including component declarations in otherwise failing modules). In particular:
- Goldberg1bOrderRelease.sharp_final
- Goldberg1bPortable.extreme_inner_derivative_scale
- Goldberg1bPortable.extreme_inner_one_derivative
- Goldberg1bPortable.extreme_inner_profile
- Goldberg1bBulk.unique_bulk_profile
- NoWanderingDomains.goldberg_nonpole_eventual
- Goldberg1bBoundary.factor_schwarz_pick
- NoWanderingDomains.diameterQ_boundary_identity
- Goldberg1bSeries.term_column_sum
all depend only on [propext, Classical.choice, Quot.sound]. The entire run failed: the bulk ray module, factor deficit, inverse diameter map and double-series order exchange still had compiler errors. These were patched, not declared certified.

New source modules: Problem1bRaySelection, Problem1bActualRays, Problem1bBoundarySelection and Problem1bBoundaryConvergence implement the actual moving-ray coefficient, phase selection, local uniform boundary profile, domain membership and outer derivative. Problem1bSeriesProduct implements the odd logarithmic series and product. Problem1bDiscriminantCore implements the theta monomial S/T formulas and the finite-orbit maximum principle. PROBLEM_1B_DISCRIMINANT_BRIDGE.md supplies an alternative mathematical proof of the classical series identity through the discriminant ratio, avoiding a missing triple-product theorem. The actual discriminant numerator transformations, uniform cusp normalization, even-factor cancellation and cube-root continuity step remain to be formalized.

Problem1bFullRelease is an explicit versioned port of the original release contract to the shared v4.33 analytic-order class. It retains the original B series and every conjunct of the rigidity and critical targets. It includes a script for the unconditional critical_final, but this has not compiled yet. It has only the conditional helper rigidity_of_series_identity, not rigidity_final. The v4.19 release script remains unchanged. The integrated audit now also requires all three original final declaration names; it deliberately fails closed until the missing one is actually supplied. Latest workflow trigger 1e1dfebf4f1973f906ecd9bb93a4c9db95a63a8e653b11fe5561039cf17ae97e includes the corrections to the last observed errors. At this checkpoint the full extended theorem is NOT certified; no external review, priority claim, announcement or submission was made.


## G18: all three exact release scripts present; kernel certification still incomplete

Run 49816500997 (1e1dfebf4f1973f906ecd9bb93a4c9db95a63a8e653b11fe5561039cf17ae97e) certified the complete MovingSchwarz and BoundaryCoordinates modules, in addition to the prior leading limit, inner rigidity, bulk uniqueness and off-pole estimate. It failed in BulkInputs (inference of constant in a limit), SeriesRearrange (Fubini orientation), DiscriminantCore (membership elaboration), and RaySelection (one redundant tactic and an untyped filter index). Fixed the observed diagnostics in commits 8e32d8468f30b9fa428d9655d19581ac02c3b7185c663f27b6bb9392a21ac94c, 43e2fdb8034153de11b3eb0033123758b1a9be0725064e28e2b291064cbd0b55, 64282b4fa54d90cca8abd60d8a478695bf3b330d1d325f20042ab78b9a053cb5 and c75df0cdd8f1e0e45b67bd77459382fcf8ad9d0f72a1a25110ccf0c5cc53c1fd respectively.

New proof scripts for the exact series bridge:
- Problem1bDiscriminantTransforms: discriminant translates, S/T formulas and the middle transform derived by S,T^-2,S.
- Problem1bDiscriminantOrbit: actual three holomorphic ratios and their finite modular orbit.
- Problem1bDiscriminantCusp: uniform cusp normalization of theta and discriminant ratios, and the maximum-modulus conclusion.
- Problem1bSeriesIdentity: even factor cancellation, discriminant q-product, equality of cubes, local uniform majorant for continuity and connectedness selection of the cube root normalized at zero.

Problem1bFullRelease now contains all three original theorem declarations sharp_final, rigidity_final and critical_final, with the original series and no added assumptions. This is a source-level assembly, NOT a certification. The exact series bridge and remaining downstream rigidity modules have not passed the compiler. The original release gate is still closed; the unified-toolchain CI checks all three exact names and their standard axiom dependencies. Latest full trigger a01029b20f37d766989fc0c9e90941a3ff871c329e0cc0183858490b104bd235. No claim that all scripts compile, no independent review, no verified priority and no publication or external submission.


## G19: fix observed root diagnostics; preserve exact release contract

Independent re-audit of completed run 49841123894 (a01029b20f37d766989fc0c9e90941a3ff871c329e0cc0183858490b104bd235): 156 printed axiom reports, 145 restricted to the three standard axioms (11 included sorryAx because of failed elaboration); 129 explicit STANDARD AXIOMS gate checks passed. Fifteen modules failed, of which four were primary diagnostic sources and eleven were downstream import failures. In particular Goldberg1bOrderRelease.sharp_final, the exact analytic-order class equivalence, the inner profile and the bulk uniqueness lemma were certified in that completed run. The whole release gate was not green.

Commit 1001dfe53ccaad10c3ff4f2cf724ab862416bf4db1f87d9d5737bb6c2d50c6bd addresses the five primary diagnostics in BulkConvergence (explicit x-c nonzero; directed Schwarz inequality calculation), SeriesProduct (direct HasSum addition), DiscriminantCore (explicit maximum inequality rather than unreduced set membership), and RaySelection (eliminate eventual False via eventually_atTop). No theorem statement or mathematical assumption was changed.

The exact release definition block in Goldberg/Problem1bReleaseTargets.lean and research/upstream/Problem1bFullRelease.lean was compared after whitespace normalization and the single explicit disk namespace replacement; the blocks are identical. This is a source comparison, not a proof of cross-toolchain equivalence. The new analytic-order class equivalence has its own previously certified theorem.

Commit f704afdb04aa09191c37f76d0bb8aafb40b1504e1ea7458b58fdc46d3a82b648 extends the integrated workflow push paths to all upstream proof sources and the portable source. Run 49878350790 was observed in progress. Certification of the changes and all three integrated final declarations remains pending a completed successful run. No novelty or publication claim is implied.


## G20: four previously blocked modules certified; repair the next independent frontier

Completed CI run 49878350790 at f704afdb04aa09191c37f76d0bb8aafb40b1504e1ea7458b58fdc46d3a82b648 confirms all four G19 root modules (BulkConvergence, SeriesProduct, DiscriminantCore, RaySelection) now compile with standard axioms. 170 printed axiom reports, 160 standard-only and 10 containing sorryAx from unsuccessful elaboration; 144 explicit gate checks pass. Eleven modules fail (three primary modules, eight downstream imports), versus fifteen in G18. All three original integrated final statements remain mandatory.

Commit 018eb0bf4c68e64e23025ce35c870b3d02078d2a02bf4de15ad525970eb5305c fixes the actual diagnostics in CriticalCore (eventual equality orientation), DiscriminantTransforms (explicit modular denominator, correct equality orientation, even-power simplification), and ActualRays (typed real/complex limits and redundant tactic). Run 49891774203 was observed in progress.

Commit 46e913c5acbcf458a9e63f51db541be58419697dbcf4004be9a6aeee2363e815 moves the unchanged generic compact composition theorem to Problem1bLocalUniform so the boundary selection proof no longer imports the critical scaling module. The CI copies, compiles and audits this new module. Also corrects the analogous derivative congruence orientation in CriticalZeros and makes a maximum inequality explicit in BoundaryConvergence. Commit 70d18cef3a48cd7d0629e55756de9bbc78047de5d506c6ddede55ca5e6aebe0e makes thickening membership explicit in the shared theorem. The full-chain run 49892063669 for the latter revision was observed pending, superseding the intermediate queued run. None of these new source repairs are claimed certified until a completed compiler/axiom audit verifies them. No final release statement was weakened. No external review or verified novelty claim.


## G21: critical scale and actual ray coefficients certified; three independent blockers remain

Completed CI run 49892063669 at 70d18cef3a48cd7d0629e55756de9bbc78047de5d506c6ddede55ca5e6aebe0e: 185 printed axiom reports, 170 standard-only, 15 containing sorryAx from unsuccessful elaboration; 154 explicit gate checks pass. Eight modules fail, versus eleven in G19. CriticalCore, CriticalScale, LocalUniform and ActualRays now compile with standard axioms. The actual critical equation, localization, scaled profile, compact composition and ray coefficient are kernel-certified. Three primary failing modules remain: CriticalZeros (derivative expression elaboration and composition normalization), DiscriminantTransforms (coercion of the T-action), BoundarySelection (square inequality and empty compact set). Five downstream modules could not import these dependencies.

Commit 6efd603ffed641a1fd244917238312a99cdcdea6f2aa5c4d4949423cbd9afe9a repairs the observed diagnostics using explicit derivative types, modular coercion, positive right-hand-side square comparisons, and direct empty-set uniform convergence. Run 49904850152 was observed in progress. These source corrections are not yet certified.

The historical source (Eremenko, Goldberg's constant and its relatives, rendered p. 1 dated April 4, 2015) was rechecked: 1(b) asks for the unrestricted maximal derivative. The already verified elementary quadratic construction in Goldberg/Problem1b.lean answers that historical question. The novel-candidate result is the sharp radius-constrained logarithmic asymptotic and associated rigidity, not the unrestricted unboundedness and not A₂. Commit fa88807f052319bebaa9b2273c07f21ddac5db4cf363894ac202f5820e8ac33f adds problem1b_unbounded to the shared analytic-order toolchain as a direct consequence of the certified constructive lower bound; the new declaration is mandatory in the CI audit. Run 49905030755 was observed pending. This is a new port/corollary, not a new priority claim. All three original extended release declarations remain mandatory and unchanged. No announcement, external review, or originality certification has been made.


## G22: the critical zero and boundary selection are certified; two independent remaining compilation frontiers

Run 49905030755 at fa88807f052319bebaa9b2273c07f21ddac5db4cf363894ac202f5820e8ac33f: 197 printed dependency reports, 188 standard-only and 9 containing sorryAx from unsuccessful elaboration; 172 named gate checks passed. Five modules fail, versus eight in G21. CriticalZeros, DiscriminantTransforms and BoundarySelection all compile. The new problem1b_unbounded corollary also passes. In particular extreme_critical_bulk, extreme_diameter_identity and all three discriminant monomial transformations are certified. The original sharp_final is already certified in OrderRelease; the exact shared final module has not yet compiled. Root diagnostics now arise in DiscriminantOrbit (positivity under set membership and pointwise division elaboration) and BoundaryConvergence (denominator commutativity, coercions, explicit derivative expressions and rotation). DiscriminantCusp, SeriesIdentity and FullRelease were blocked by imports.

Commit cc0626b6c3fc0dcbb8a4761acb1991c7f86d62472e31cd288168ba93f4c035f5 addresses the observed diagnostics in both root modules. Run 49912098218 was observed in progress. Commit 0c14bd0ba984a6678809698e30c331c1e26cc0893761bd0c3c3318c4649b494f separates the original release definitions and the actual sharp_final and critical_final into Problem1bReleaseCore (same namespace and types), leaving the series-dependent rigidity assembly in FullRelease. Both modules are now mandatory in CI; FullRelease still prints all three final declarations. Run 49912157781 was observed pending. The release definitions from SharpLimit through CriticalRigidity compare exactly to Goldberg/Problem1bReleaseTargets.lean after stripping whitespace and replacing Goldberg1b.disk with Goldberg1bPortable.disk. This is a source comparison, not a cross-toolchain kernel equality proof. No final declaration is claimed certified by the new run until its completed logs are checked. No independent review or novelty certification.

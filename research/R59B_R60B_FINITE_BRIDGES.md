# R59B / R60B: finite stationarity bridge and reuse of the checked G1 table

Status: seven new source declarations, awaiting compilation. No full mathematical gate closed. No change to model, conjecture, or mandatory publication gate.

## Verified CI evidence before changes

Main run 49776338720 on 819e2961 completed exact arithmetic certificates (including both newly committed short theta scripts) and placeholder scan successfully. The Lean build was executing when inspected. The committed G1 script asserts outputs [819357251,597968795,543248778,655285563] at scale 10^9 and the G8 script asserts rounded upper 3.435062. These are arithmetic tests, not proofs of actual analytic input. Upstream run 49772915104 on 940dcb5a confirmed four of five RealFourierHeight declarations with only propext, Classical.choice and Quot.sound. The remaining error is elaboration of ContinuousAt.comp. Give both ContinuousAt functions explicit types and use ContinuousAt.comp' from the pinned Mathlib. R55I run 49774403824 still executing scalar boxes; no actual point verification claimed.

## R59B: same weights for the entire realized velocity space

For active marks p_i = r u_i and d=r t, the actual R59A motion gives radial derivative divided by two
(1-r^2) Re(a conj p_i) - Re(c K_i),
K_i=conj(p_i)/(p_i-d)-r^2 conj(p_i)^2/(1-d conj(p_i)).
Since 0<r<1, (1-r^2)r is nonzero and both a,c range over all complex numbers. Therefore the realized velocity space is exactly the image of the four-real-dimensional map
(a,b) -> (Re(a conj u_i + b K_i))_i.
No descent at the actual minimizer implies the image avoids the strictly negative orthant. The already checked stationary_dual_weights applies to this *single* image subspace, giving common normalized nonnegative weights. Evaluating with (a,b)=(1,0),(i,0),(0,1),(0,i) yields both complex equations, not four unrelated choices of weights.

Since |u_i|=1, conj(u_i)u_i=1. The equality
conj(p_i)/(p_i-d)=conj(u_i)^2/(1-t conj(u_i))
holds by cross multiplication; denominators are nonzero since d is not a mark. The second kernel term rescales to r^4 conj(u_i)^2/(1-r^2 t conj(u_i)). This proves the normalized equation directly, without dividing by t. It includes a critical point at zero. Sum with the common weights to obtain precisely the two kernel expressions in R53. The conjugate barycenter follows by conjugating the first equation (weights real). The known R36 interior and two-support exclusions and R53 three-support reduction then apply. The actual analytic realization of the velocity family (R59A) and its connection to the exact Configuration minimizer are still separate obligations. Three source-level statements implement this finite bridge; not yet kernel verified.

## R60B: no new table is needed to accommodate uniform projection

Let R=159688/1000000. The uniform error budget from R57–R60 is exactly
(473/1000)*R/(1-R)^2+30*R^7*(7-6R)/(1-R)^2 < 10765/100000.
The previous R24 four-box table contains fixed allowance 77000000/10^9=.077. The maximum of its four checked integer outputs is 789012631. Replacing the allowance by .10765 gives a new uniform upper bound
789012631/10^9+3065/100000 = .819662631 < .82 < .99.
This reuses the established finiteMajor soundness proof with an additive adjustment to its error parameter. No new convolution code or new input coefficient table is necessary. It is an alternative to the smaller-sample replay, with the original coefficient boxes. The two alternatives must not be conflated: the 34-sample script has its own new rounded inputs. The revised theorem requires the actual OLD coefficient boxes and a valid uniform-error bound. Four source-level statements provide the exact scalar budget, maximum, conditional revised majorization, and incompatibility with actual G1StationaryData under a genuine derivative bound. No claim that these analytic inputs have yet been established.

## Next critical tasks

1. Obtain actual R55I numeric checker result; fix any genuine domain/semantic proof errors. Connect all 22 actual modular values, not just scalar expressions.
2. Finish RealFourierHeight and then actual symmetry, summability/aliasing, modular envelope and strip deficit. The existing conditional coefficient lemmas cannot be substituted for that link.
3. For R59, transport the actual supported Beltrami solution, first-order estimates, normalization and mark motion to the model. Independent mathematical review of R59A remains necessary.
4. Instantiate actual G1 boxes, projection and critical point data, or validate the smaller sample route formally. G8 and global assembly still need the same shared analytic bridge.

Gate counts unchanged: core 0/8, analytic 0/8, unconditional 0/1, publication 0/2. R54 technical checkpoint previously passed. No claim of breakthrough.

R60D: main run 49776338720 confirms arithmetic, library compilation and 219 standard dependency declarations; only mandatory publication gate fails. Newer main 49777612828 confirms all three R59VelocityBridge declarations (common weights, kernel rescaling, normalized dual), and three of four R60UniformG1 declarations with standard dependencies. Its sole compile error is r60_uniform_four_box final linarith: norm_num rewrites the List.getD notation in only one of the bounds. Compose the actual inequalities hh.trans hu before replacing the numeral S by 10^9, eliminating the list expression entirely. This is a targeted repair pending CI; it does not establish actual analytic input enclosures or R59 realization. R54 previously passed but current expanded active library must be rechecked. No core mathematical gate closed.

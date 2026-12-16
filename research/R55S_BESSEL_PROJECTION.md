# R55S — Bessel projection: sharper common analytic bridge, four-box G8, restored G1 threshold

Status: classical analytic lemma with exact rational replay and new Lean scalar sources; **not** an unconditional theorem about configurations. Previous R55P verified 22 actual (3,1) sample intervals. No core or shared dependency gate is counted as closed. The actual R55Q/R55R workflow at 0547ca1a was still in progress when inspected. No priority claim.

## 1. Common projection lemma (classical proof)

Let e be any continuous complex-valued function on the unit circle, with normalized angular measure dx on [0,1] and coefficients e_j = integral e(x) exp(-2 pi i j x) dx. Suppose sup|e| <= eta. For a finite set J of distinct integer modes, put p_J(x)=sum_{j in J} e_j exp(2 pi i j x). Orthogonality gives integral |p_J|^2=sum |e_j|^2 and integral e conjugate(p_J)=sum |e_j|^2. Expanding integral |e-p_J|^2 >=0 proves sum_{j in J}|e_j|^2 <= integral |e|^2 <= eta^2. No absolute convergence of the error Fourier series and no infinite Parseval identity are assumed. For nonnegative weights w_j, finite Cauchy-Schwarz yields sum w_j |e_j| <= eta sqrt(sum w_j^2). Let finite sets exhaust the desired indices when the weight squares have a finite sum. This proves an absolute weighted coefficient bound, stronger than merely controlling the value at a single beta. It applies to the actual difference between a continuous logarithm on the center circle and its finite Laurent polynomial; the logarithm exists on an annular neighborhood so continuity is sufficient.

For 0<R<1 the exact geometric weights give:
- j>=0, w_j=R^j: sum w_j^2=1/(1-R^2).
- j>=1, w_j=R^j: sum w_j^2=R^2/(1-R^2).
- j>=1, w_j=j R^j: sum w_j^2=R^2(1+R^2)/(1-R^2)^3, obtained by differentiating the geometric series twice on a compact subinterval of (0,1).
- j>=0, w_j=R^j, together with the distinct mode -1 of weight |c|: sum w_j^2=1/(1-R^2)+|c|^2.

For m zeros, the exact negative Laurent coefficients yield sum_{j>=1}|g_-j| R0^j <= m sum_{j>=1} r^j/j <= m(r+r^2/(2(1-r))), where r=R0^2. This only uses 1/j<=1/2 for j>=2, preserving the exact first moment.

## 2. R55Q–R56: stronger Jensen margin

Retain the existing R55 source notation g=A0-6 pi t+3u+v+e, where u and v have zero mean, sup|u|<=U=.26, sup|e|<=W<2.8, the positive weighted coefficients of v are bounded by P<.34, Re A0<=-1.7, |t|<=E=.05063, R=.159688, r=.0255. Use the first Bessel bound for e including its mean and the second for 3u (zero mean). The actual negative Laurent contribution is bounded using the true zeros as above, not by a second approximation to e. With 1/sqrt(1-R^2)<507/500, the upper cap becomes
-1.7+6(22/7)E+(507/500)2.8+.34+3UR(507/500)+3(r+r^2/(2(1-r)))
=112458331240229/42634375000000 < 2.65 < 3.49.
This is a sharper scalar margin than R55SupProjection's 3.2 and does not require Wiener algebra. The actual modular envelope, fixed-axis identities, alias, inverse and actual projection still need integration; the finite-core alternative remains available. New scalar declarations in Goldberg/R55SupProjection.lean await CI.

## 3. R57: four-box G8 certificate now passes

Retain the R57A short certificate's original 34 theta samples, signed mode cutoff 16, finite cutoffs (10,6,10,8), coefficient enclosures and rounding rule. For K=g0-cg_-1, the truncation-error contribution to K and all positive weighted coefficients is now bounded jointly by eta sqrt(1/(1-R^2)+|c|^2) instead of eta(1+|c|+R/(1-R)). This follows from the fourth Bessel formula, and is valid even if the error modes have arbitrary complex phases. Use the refined true-negative-moment bound. No change to the finite cancellation, no removal of a truncation error or a box.

A local exact Fraction/integer-interval replay using a transcription of the repository's cert_extra interval primitives gave the four integer caps at scale 10^12:
3488124023610, 2879427554397, 2347962032519, 1889303390939.
Maximum 3.488124023610 < 3.49, so four closed equal t boxes now suffice where the earlier four-box attempt failed. The new independently reproducible script research/round/check_r55s_g8_bessel.py uses the repository interval primitives directly and asserts these exact caps. Retain the eight-box and 64-box proofs as fallback; their larger margins may be preferable for final publication. No claim that the actual G8 modular sample enclosures or Bessel projection have been kernel-checked.

## 4. R60: original strict .8 G1 interface restored

For R=.159688,
R^2(1+R^2)/(1-R^2)^3 < (.17)^2 exactly.
Thus the uniform error eta<=.473 gives an absolute derivative-weighted sum <=.473*.17=.08041. Retain the old conservative polynomial tail 30 R^7(7-6R)/(1-R)^2. The total new budget is <.0811. Replace the old .077 allowance in the four verified integer outputs; the upper maximum is <=.789012631+.0041=.793112631 <.794<.8<.99. This does not rely on an unproved l1 bound on all error coefficients. The existing original G1ShortInputs threshold .8 can be retained once the actual analytic inputs are verified. The strict critical existence bound <1 also follows. Three scalar/table theorem sources appended to Goldberg/R60UniformG1.lean, awaiting CI. No critical point or admissible variation is claimed formally constructed.

## 5. R55Q diagnostic repairs

Upstream run 49780713912 failed in SourceDeficit (beta reduction under integral congruence, unfold local P before coefficient definition, inverse exponential rewrite order, closure endpoint orientation), ActualThetaEnvelope (strict vs weak multiplication argument), ConfigurationLogLift (beta reduction under the exponent). Patches in 9c929d6b, 326d6a85, 49dd524b target exactly those diagnostics, with theorem statements unchanged. The periodic log already has a subsequent simp repair. Re-run on the new revision; none of these edits is itself a compiler success.

## 6. Remaining exact gates

R55Q/R55R: actual modular fixed axis, envelope, evenness, absolute reconstruction, DFT alias and inverse application; latest CI results, not source counts, determine technical status. R56: instantiate actual configuration lift or independently validate and formalize the finite-core alternative. R57: actual G8 theta samples and finite cancellation/analytic connection (the four-box arithmetic now passes locally). R58: actual minimizer and preservation of local orders (classical proof already in R47/R52, no Lean construction). R59: realized Beltrami variation at an actual minimizer, not merely the checked finite velocity/straightening algebra. R60: actual G1 theta samples, Bessel and derivative bound, critical-point existence and stationary contradiction. R61: unchanged-model unconditional theorem, exact witness cutoff and unified dependencies. R62/63: independent review and priority/publication. No gate or acceptance criterion weakened.

Core 0/8, shared analytic groups 0/8, integrated theorem 0/1, publication 0/2. Arithmetic improvements are not mathematical gate closure.

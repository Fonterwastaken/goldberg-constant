# R55L — source-strip deficit bridge (not a whole gate)

Four new Lean sources in SourceDeficit.lean, pending CI on the pinned upstream toolchain. The module uses actual Fourier integrals from RealFourierHeight, not a presumed coefficient array.

Let F be a holomorphic degree-one strip map from |Im w|<h to |Im F|<H. Write F=w+c+delta, where c is the horizontal mean of F-w and delta has zero mean at every height by goldberg_periodic_mean. Write t=Im c and u=2 pi i delta. For each 0<y<h, set eps_y=H-y. The map bound implies
Re u(x+iy)>=-2 pi(eps_y-t),
Re u(x-iy)<=2 pi(eps_y+t).
The means are zero, so the two nonnegative deficits Re u(x+iy)+2 pi(eps_y-t) and 2 pi(eps_y+t)-Re u(x-iy) have exactly the respective means 2 pi(eps_y-t) and 2 pi(eps_y+t). Integrating against the unit-modulus phase bounds every nonzero Fourier coefficient by the mean. Constants contribute zero, since the phase integral is zero at integer nonzero n. This proves |P|<=2 pi(eps_y-t), |M|<=2 pi(eps_y+t) for the real-part Fourier coefficients on the upper and lower lines. The first three new lemmas isolate this exact argument (the lower bound follows by applying upper_deficit to the negative real function).

For n>=1 set q=exp(-2 pi n y) in (0,1). The actual real-part Fourier height equation gives q^2 A_n+conj A_-n=2q P and A_n+q^2 conj A_-n=2q M. Eliminate without assuming A_n or A_-n real: (1-q^4)A_n=2q M-2q^3 P and (1-q^4)conj A_-n=2q P-2q^3 M. Norms and triangle inequality give
|A_n|<=4 pi [q(eps_y+t)+q^3(eps_y-t)]/(1-q^4),
and the opposite formula for |A_-n|. The fourth lemma formalizes the elimination and norm comparison. Let y approach h from inside; q approaches R0^n, eps_y approaches H-h. All denominators remain nonzero as h>0. This gives the precise bounds in R55_FOURIER_JENSEN_CHAIN.md. The passage to the limit requires no boundary extension of F. The shared source-deficit formulas are necessary for the R55, G8 and G1 certificates, so they should be integrated once, not reimplemented per profile.

The source-level statements do not yet instantiate the actual map F, construct u from it, or prove convergence of its series or projection. These are explicitly remaining steps. R55L uses existing Mathlib integral_exp_mul_complex and intervalIntegral.norm_integral_le_integral_norm. No trust changes. Do not count as a verified gate until CI and actual application.

Global release remains blocked by actual R55B sample assembly, full R55C/D integration, all unconditional exclusions, actual minimizer and R59 realization, cutoff and unified final theorem. Core 0/8, analytic 0/8, theorem 0/1, publication 0/2.

R55M: the actual center-height identification and line continuity are now stated separately, and r62_actual_deficit applies both one-sided integral bounds to the genuine center coefficients of a holomorphic periodic strip function. It uses no arbitrary coefficient table or reality hypothesis. The remaining analytic input is the actual normalized strip map's zero horizontal means and one-sided constraints, then the edge limit and series/Poisson projection. Three additional source declarations; all await CI, not a closed mathematical gate. Previous R55I scalar certificates remain verified.

R55N: two further source statements construct the normalized perturbation from an actual degree-one strip map. The periodic mean gives c, u=2pi i(F-w-c) and zero means; upper/lower bounds on the map give one-sided deficits and |Im c|<=H-h. Taking y to h uses ContinuousWithinAt.closure_le on the scalar rational-exponential majorant, never a boundary extension of F. The theorem r62_normalized_strip_map now states the entire common source coefficient bound used in all three certificates, conditional on the actual degree-one map hypothesis (geometric bridge) rather than on coefficient arrays. All nine R55L–N source declarations await CI. Actual map construction/classification, summability and projection remain unverified. No full mathematical gate closed.

# R56: reduction of every (3,1) configuration to the fixed monodromy

Status: classical reduction, not a kernel-checked theorem or a release. It explicitly invokes published geometric function theory, and still needs the actual analytic/numerical certificate proved in Lean. No claim that all (3,1) configurations have been formally excluded.

## Radius and word length

Let f be any member of F2 with multiplicity profile (3,1) and radius <=51/2000; interchange 0 and 1 by 1-f if needed. The image of a positively oriented circle enclosing the finite marked set has winding numbers (3,1) by the argument principle (or the explicit logarithm increment of R52). It avoids 0,1. Since the windings are positive and distinct, the conjugacy class is nonperipheral and hence hyperbolic for the universal modular covering. This uses the identification of the peripheral generators A and B in Bergweiler–Eremenko, Goldberg's constants, J. Anal. Math. 119 (2013), 365–402, sections 2–3, not just Corollary 5.2 (which explicitly assumes extremality).

The annulus r0<|z|<1 with r0=51/2000 lifts to the cyclic cover corresponding to this word. Hyperbolic Schwarz comparison (or strip width, already verified separately) gives
log(2000/51) <= pi^2/acosh(|tr w|/2).
R47's scalar proof bounds |tr w|<18. Since a Gamma(2) matrix has odd diagonal entries, even off-diagonal entries and determinant one, its trace is 2 mod 4 (and so is its absolute trace). Thus |tr w|<=14.

Take a cyclically reduced representative w. Its abelianization is (3,1), hence its length L is even and >=4: L-4 is twice the total number of inverse letters. The stronger EVEN-length estimate of Bergweiler–Eremenko Theorem 3.1, equation (3.4), is |tr w|>=4L-6. Consequently 4L-6<=14, so L<=5, and evenness forces L=4. There are no inverse letters; exactly three A and one B occur, so every such word is a cyclic rotation of A^3B. The associated matrix, up to sign and conjugation, is W=[[11,-6],[2,-1]]. This derivation is valid for any configuration at the radius cutoff, with no extremality assumption and no general small-word enumeration. The actual monodromy identification and the published even trace estimate remain formal dependencies.

## Fixed-axis lift and orientation

The real Mobius map T(w)=3+sqrt(6)*(i exp(Lt*w)-1)/(1+i exp(Lt*w)), Lt=2 acosh(5), conformally maps |Im w|<pi/(2 Lt) to the half-plane. Its attracting fixed point under shift w->w+1 is 3+sqrt6; direct matrix multiplication gives T(w+1)=W T(w). A deck-conjugation of the original lift (by an element of Gamma(2)) makes its monodromy W, leaving lambda unchanged. Composition with T^{-1} gives the actual degree-one strip map used by R55. The positive orientation follows from the actual winding numbers (3,1); inversion of W would negate both. This step must be connected to the genuine ConfigurationLift/GlobalDeck definitions in Lean.

## Terminal contradiction and exact scope

With this normalization, R55_FOURIER_JENSEN_CHAIN.md and R55_SUP_PROJECTION.md reduce the Jensen potential at the actual 1-point to the fixed 22 sample certificate and the universal strip estimates. The uniform-error scalar cap is <16/5, while the actual Jensen lower bound is >=349/100. The strict gap survives without Wiener l1 composition estimates. This resolves the *classical classification gap* between the fixed-axis derivation and the full multiplicity profile, provided all analytic and numerical premises in that derivation are valid. It is not a new unconditional proof in Lean: the point bounds have not yet passed the kernel, the real Fourier and source strip bounds have not been integrated, the actual peripheral correspondence and the even trace estimate have not been formalized. R56 and the original core gate exclude31 remain open.

## Implication for the global proof

R57 still requires (3,2) and the two trace-14 exclusions; R58 the actual minimizer with collision preservation; R59 the realized quasiconformal variation; R60 the actual stationary G1 contradiction; R61 the unconditional unchanged-model theorem and unified toolchain; R62 independent mathematical review; R63 priority and release. A library build passing is not any of these results. No publication as a breakthrough is authorized by this note.

# R77 — classical simplification and adversarial audit

## Published starting points

Goldberg's extremal-existence theorem is explicitly recalled on p. 1 of
Bergweiler–Eremenko, *Goldberg's constants*, J. Anal. Math. 119 (2013),
365–402, arXiv:1111.2296. Their Theorem 1.5 identifies the two-point
extremal, Theorem 3.1 bounds traces by reduced word length, and
Corollary 5.2 lists the three cyclic words for an A₂ extremizer, using
a numerical comparison. In the present argument retain the exact
cutoff and trace/slit comparisons in R66, rather than relying on the
rounded decimal in that corollary (some printed decimals there contain
typographical errors). These are published inputs, not new results of
this project. A Lean import of their statements has not been supplied.

## Remove the finite-core area comparison from the classical critical path

The trace/slit argument in R66 gives only the three positive oriented
words A²B, A³B, A²BAB below the cutoff. The following alternative
does not require the finite-core geometric estimate.

* The mass profile (2,1) with just two distinct points is excluded
  strictly below μ by the definition of μ. The remaining (2,1) case
  has three distinct simple marks.
* The R65/R74 G8 Jensen argument uses only total zero mass three,
  an actual 1-point, the actual fixed (3,2) monodromy and the fact
  that all marks lie within r₀. Its product representation repeats
  the zeros according to their multiplicities. Neither the negative
  moments nor the upper and lower inequalities assume the two
  1-points are distinct. Hence it also excludes every nonsimple
  (3,2) configuration.
* The direct (3,1) argument below excludes all multiplicities of
  that profile, without finite-core area, Bessel or negative-moment
  arguments.

This replaces, not weakens, the finite-core exclusion, assuming the
actual Fourier/lift hypotheses have been established. The finite-core
route remains an independent backup.

## Direct Poisson estimate for (3,1)

Use the actual fixed-axis notation and coefficients from
R55_FOURIER_JENSEN_CHAIN.md. On the normalized unit circle let
g=A₀−6πt+3u+v+e, where v is the unperturbed signed target series
Σ_(n≠0) A_n s^n ζ^n, e is the difference with the exponential
composition, and u has zero mean. The actual source inequalities give
|t|≤E, sup|u|≤U, |s| and |s|⁻¹≤σ; the target envelope and coarse
DFT boxes give sup|e|≤W<2.8 by the same uniform exponential
difference bound as R55. Re A₀≤−1.7.

Let P denote harmonic Poisson extension of boundary real parts.
For |β|≤R₀<R, the positivity and normalization of the Poisson kernel
give P(Re e)(β)≤W. The zero mean and individual Fourier coefficient
bound |u_n|≤U yield
|P(Re u)(β)|≤2UR/(1−R).
For v, use both signed target modes, not just the positive ones:
|P(Re v)(β)|≤P₂, where
P₂=Σ_(j=1)^8 (pos_j+neg_j) σ^j R^j + 1280 (bR)^9/(1−bR).
Here the stored pos and neg arrays are the exact R51 magnitudes
in units of 1/1000; b=.38 bounds the s-weighted target tail
since q₀σ≤b. In particular P₂<.7 by exact rational arithmetic.
The harmonic extension of Re g is exactly the Poisson integral of
log|f(R₀ζ)|, since the removed ζ³ factor has modulus one on the circle.

Consequently its value J at any actual 1-point satisfies
J≤−1.7+6πE+6UR/(1−R)+2.8+.7<3.1.
This contradicts the actual Poisson–Jensen lower bound J≥3.49.
No estimate on the actual negative Laurent modes is necessary.
R77DirectPoisson.lean records the exact scalar inequalities.
ActualJensenLower.lean links the normalized Poisson identity
to total zero multiplicity, including repeated marks.

## Compactness and finite matrices

R77Compactness.lean gives explicit candidate maximum-modulus
propagation of uniform Cauchy control from enclosing circles,
and exclusion of constant finite/infinite limits using the existing
actual configuration lemmas. To finish formal attainment, use the
normal-family subsequence, exclude poles by local maximum modulus
on small circles, pass to a holomorphic limit on the whole disk,
and preserve masses on each surrounding circle using Rouché or
logarithmic contour convergence. This is not yet a Lean theorem
of existence. In the classical argument Goldberg's published theorem
already supplies attainment.

R77WordConjugacy.lean explicitly computes the three signed matrices
and proves conjugacy under cyclic rotation; the actual covering
monodromy-to-word identification and global trace theorem still
require a formal proof.

## Independent review packet (not an independent review)

The candidate must be checked by a mathematician not involved in
its construction. Reviewers should attempt to falsify, in order:
1. exact harmonic cutoff and correspondence of the model with BE;
2. actual covering monodromy, positive orientation and trace bound;
3. fixed-axis point boxes, exact signed coefficients, uniform source
   expansion, and G1/G8 projection soundness;
4. R59D realization of the deformation by a normalized Beltrami
   solution, especially the first-order operator estimate and
   extension across the circle;
5. finite dual stationarity, support cardinality and uniform
   stationary gap in the collision limit.

A review of a conditional scalar bound does not certify the full
proof. A reviewer must have access to the actual functions and
the dependency graph. No referee has been obtained in this
iteration; no submission or priority claim is authorized.

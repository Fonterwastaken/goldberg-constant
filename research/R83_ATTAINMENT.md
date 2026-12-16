# R83 — attainment of the original infimum

This is a classical proof of the compactness/attainment obligation for the
actual Configuration model, and a candidate kernel formalization of it.
It does not prove the conjecture A₂=μ. Attainment itself is a known
Goldberg result; no novelty is claimed for this argument.

## 1. Uniform Euclidean bounds from spherical Montel

Fix r₀<1 and let F be all actual configurations enclosing their two
finite marked fibres in |z|≤r₀. On the annulus r₀<|z|<1 their functions
are holomorphic and omit 0 and 1. The pinned strong Montel theorem
gives spherical normality there. Its ball proof has a stronger local
dichotomy: every sequence has a subsequence either converging to
infinity locally uniformly in the spherical metric, or converging to
a finite holomorphic function locally uniformly in the Euclidean metric.
The three finite branches and the reciprocal-infinity branch are
explicit in that proof. R83MontelDichotomy retains this information,
without adding a hypothesis of finite limit.

Given any spherical limit g on the annulus, apply the ball dichotomy
to the converging subsequence on a small ball around each point.
Uniqueness of the pointwise spherical limit proves that on the ball
g is everywhere finite or everywhere infinite. In particular these
two sets are relatively open in the annulus. On each circle |z|=R,
r₀<R<1, connectedness implies that g is entirely finite or entirely
infinite on that circle.

The latter is impossible: compact spherical convergence to infinity
would force |f_n|>1 everywhere on the circle for all sufficiently large n.
But the winding obstruction of R46InfinityExclusion gives a point
with |f_n|≤1 on every enclosing circle, for every actual configuration
with unequal zero and one masses. To recall why: if |f|>1 throughout
the circle, log(1−1/f) is single-valued near it and the integral of
its derivative is zero. That integral is 2πi times the difference
of the two multiplicities, a contradiction.

Now suppose the entire family is unbounded on such a fixed circle.
Select f_n and z_n on it with |f_n(z_n)|>n. Pass to a spherical
subsequence, then to a further subsequence with z_n→z on the circle.
The spherical limit is finite at z by the preceding argument.
Apply the ball dichotomy on a small ball at z to this new sequence.
The infinite alternative contradicts uniqueness of the spherical
limit at z. The finite alternative gives a locally Euclidean
uniformly convergent further subsequence and hence bounded values
at the moving points z_n, again a contradiction.

Thus every enclosing circle has one bound for all configurations.
By the maximum modulus principle the same bound holds on its closed
interior disk. Any compact subset of the unit disk lies inside some
enclosing circle, so the family is locally uniformly bounded on the
entire disk, in the Euclidean metric. Apply ordinary Montel there.

## 2. Actual minimizer

The explicit witnessConfig shows A₂≤1/2. If equality holds the witness
already attains A₂. Otherwise choose radii r_n in Radii with
A₂≤r_n<min(1/2,A₂+1/(n+1)) and corresponding configurations.
They satisfy a common enclosure r₀=1/2. By §1 take a locally
Euclidean uniformly convergent subsequence on the entire disk.

The limit f is holomorphic. It is not constant: the earlier
boundary separation lemma gives a point on any fixed enclosing
circle with |f_n−v|≥1/2, for every constant v. Uniform convergence
on the circle rules out a constant limit.

If f(z)=0 or 1 at |z|>A₂, take a small ball around z whose closure
is strictly separated from |w|≤A₂. Eventually this ball contains
no marked point of the original configurations. Hurwitz applied to
f_n or f_n−1 would force f to be identically equal to the marked
value on that ball, and then on the disk by the identity theorem.
This is impossible. Hence both actual fibres of f are in |z|≤A₂.

They are finite, by isolated zeros of the nonconstant holomorphic
functions f and f−1 on the compact interior disk. Each point has
positive finite order. On any circle with radius R between r₀ and 1,
the continuous function min(|f|,|f−1|) has a positive minimum.
For sufficiently large n, strict uniform closeness on the circle
holds below this minimum. The logarithm of f_n/f and that of
(f_n−1)/(f−1) then give equality of the two argument-principle
integrals individually (R82LimitMultiplicity). The two limit
multiplicities thus equal those of one original actual configuration:
both positive and unequal. This constructs a genuine Configuration
with the actual finite fibres and orders and enclosure A₂.

## 3. Formal evidence boundary

R83MontelDichotomy.lean retains the dichotomy from the pinned
strong Montel proof and derives the finite limit on each circle.
R83Attainment.lean proves the proposed chain: uniform circle bound,
whole-disk local boundedness and normality, exterior enclosure by
Hurwitz, attainment along a minimizing sequence, and finally
r83_A2_attained with no supplied minimizing sequence.
These are new proof sources, not yet kernel-accepted. Their
dependency includes R82LimitMultiplicity and the earlier actual
winding lemmas. The strict unified CI must accept the declarations
and their transitive axioms before the formal attainment gate is
closed. No global Fourier, monodromy or surgery hypothesis is
removed by merely proving attainment.

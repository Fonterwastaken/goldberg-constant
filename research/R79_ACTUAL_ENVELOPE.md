# R79 — actual continuous-line envelope and recovery

The two residual axes use c=2, (a,k)=(√2,3) or (√(3/2),5),
L=2 log(k+√(k²−1)), H=π/(2L), T(w)=c+a(i exp(Lw)−1)/(1+i exp(Lw)).
Their global modular envelope, deck, periodic-log and reflection
identities have prior standard-axiom audit evidence. The following
derivation supplies the **actual** geometric coefficient-envelope
hypothesis in ResidualFourier.lean at the classical level.

On the horizontal line at y, divide the imaginary-part numerator
and denominator by exp(Lx)>0 to obtain
Im T(x+iy)=2a cos(Ly)/(exp(Lx)+exp(−Lx)−2sin(Ly)).
For the real logarithm U=log|λ(T)| periodicity and reflection let
us restrict x to |x|≤1/2. For the two envelope heights ±Y, take
Y=2/5 and Y=1/4 respectively. Exact Taylor comparisons in
check_r79_envelope.py prove L<71/20 and L<23/5 respectively.
Hence |Ly|<71/50<π/2 or |Ly|<23/20<π/2. By monotonicity on
[0,π/2], the first cosine exceeds .14 and the sine modulus is
less than .99; the second cosine exceeds .4 and sine modulus
is less than .92. The alternating Taylor bounds at the rational
endpoints are checked in the script.

Also 1<a<2, and exp(L/2)=k+√(k²−1)<K with K=6 or K=10.
For |x|≤1/2 each of exp(±Lx) is at most K and their sum is
at least 2 by AM–GM. Therefore for G1,

Im T>2*.14/(2*6+2)>1/200,
Im T<4/(2−2*.99)=200.

For G8,

Im T>2*.4/(2*10+2)>1/50,
Im T<4/(2−2*.92)=25≤50.

The actual global envelope
|log|λ(τ)||≤π max(Im τ,1/Im τ)+log128 now gives
|U(x,±Y)|<700 or <300, using π<22/7 and log128<5.
These bounds hold continuously along the entire lines by periodicity,
not just at the 34 sample points.

Let g be the actual periodic holomorphic log, and A_n its actual
central coefficients. At height ±Y the two-height equations
from ActualTargetHeight.lean give
|A_±n|≤2 B q/(1−q²), q=exp(−2πnY), n≥1.
The check_r79_envelope.py comparisons prove
exp(−2πY)<q0 and 2B/(1−q0²)<M for (B,M,q0)=(700,1500,.082)
and (300,640,.208). It follows for all nonzero n that
|A_n|≤M q0^|n|. On ±1/20 the real-log coefficients
B_n(y)=(exp(−2πny) A_n+exp(2πny) conj A_−n)/2
for n≠0, since the linear height correction contributes only
to the mean. Thus
|B_n(y)|≤M(q0 exp(π/10))^|n|≤M qa^|n|
with qa=.113 or .29. The last exact inequalities are checked
by the same script. This is precisely hEnv in ResidualFourier.lean.
The height ±1/20 is in the strip because ±Y is.

ActualHalfGrid.lean derives the exact full-to-half-grid equality
and applies the previously audited actual alias theorem.
ResidualFourier.lean connects the two signed DFT recovery modules
to the actual periodic modular logs, removing the supplied inverse,
zero-mode, reflection and discrete-grid identities. The remaining
hEnv premise is established classically above, but this derivation
has not yet been ported into Lean. No claim is made that the source
files have compiled; the strict unified audit must verify them.
This is also not a formal proof of the subsequent actual source
composition, G1 derivative or G8 Jensen upper bound.

The scalar script uses only exact fractions, Machin's identity
for π, alternating arctan/sin/cos series and exponential positive
series with a geometric remainder bound. It was independently
executed successfully in the R79 iteration. None of the target
Fourier or projection constants was changed.

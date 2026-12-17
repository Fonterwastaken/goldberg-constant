# R104 — finite signed G8 projection and sound integer accumulation

The R103 joint kernel functional applied to the actual truncated Laurent
polynomial P has the exact value

T(P) = p_0 - a p_-1 + sum_{j=1}^M p_j beta^j.

Indeed P=L(z)+N(z^-1) with L(z)=sum_{j=0}^M p_j z^j and
N(z)=sum_{j=1}^N p_-j z^j. R103 gives T(P)=L(beta)+N(0)-a N'(0),
and N(0)=0, N'(0)=p_-1. If g=P+e and |e|<=eta on the unit circle,
then Re T(g)<=Re(p_0-a p_-1)+sum_{j>=1}|p_j|R^j+eta B, where
B^2>=1/(1-|beta|^2)+|a|^2. The actual Jensen lower bound remains R103.

For the k-th Taylor term set V_j=[z^j]v^k/k!, xi=exp(2*pi*i*c),
A_n the target central coefficients, D(n,k)=n^k A_n on retained
nonzero target modes, D(0,1)=3, D(0,k)=0 for k>1, zero outside
[-10,10]. With a=A_1 xi/3 and alpha=A_1/3, its contribution is

sum_{n=-10}^{10} D(n,k) xi^n V_-n
 - alpha xi sum_{n=-10}^{10} D(n,k) xi^n V_{-1-n}
 = sum_{n=-10}^{11} [D(n,k)-alpha D(n-1,k)] xi^n V_-n.

This follows from replacing n by n+1 in the second sum. It includes the
upper endpoint n=11 and allows complex xi without phase normalization.
The n=1,k=1 coefficient is exactly zero. The base contribution is
A_0+6*pi*i*c-A_1 A_-1/3; its real part is the one used in R74.

R104G8Finite.lean formalizes the finite functional, uniform residual
bound, and signed shift. R104ScaledSoundness.lean uses the existing
all_degrees convolution soundness at arbitrary scale and proves that
ceilDiv bounds each product and their sum. The combined signed degree
candidate preserves the signed difference until its modulus is taken.
This connects the algebraic structure of R74 to Lean; the actual
interval inequalities for the signed coefficients and finite polynomial
identification are still needed.

Executed locally: check_r104_signed.py, 120 exact Gaussian-rational
signed identities, 108 nonzero shifted endpoint checks (omitting the
endpoint changes the result), 12 exact finite kernel coefficient
evaluations. All passed.

Executed separately using live DFT65_32.lean lowerQ/upperQ arrays:
independent JavaScript BigInt outward interval arithmetic at 10^42
scale, pi via alternating atan series, exp via 40-term Taylor at x/16
with geometric remainder and powering, integer sqrt, full R74
projection recurrence with outward products at 10^12 scale. All four
original outputs agree exactly: 3488144083914, 2879446125149,
2347979447396, 1889319923985. With the R102 sharp negative part mr
instead of m(r+r²/(2(1-r))), the respective new integers are
3487143186017, 2878445227252, 2346978549500, 1888319026089.
All are below 3490000000000. The shifted endpoint contribution in
the integer recurrence is respectively 197087, 16848, 2489, 432.
These are conditional projected caps; no assertion that the DFT
enclosures already apply end to end to the actual log is made.

The original R74 script is extended to check both old and new exact
outputs; both that full DFT replay and the R104 regression are now
mandatory in the strict CI. The extended R74 script itself has not
yet been observed to pass; the independent BigInt recurrence and
local regression did pass. No new Lean kernel acceptance is claimed.
No final theorem or publication gate has been closed.

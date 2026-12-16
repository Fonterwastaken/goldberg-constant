# R80 — a second-order straightening route to the actual extremal variation

Status: classical proof candidate. This replaces the calculation of the
derivative of a normalized Beltrami solution in R59D/R66 §8 by a
second-order small-coefficient estimate. It is not a kernel-checked
theorem of realization. The aim is to eliminate the Cauchy–Pompeiu
identification of the reflected infinitesimal field and the need for
parameter differentiability of a nonlinear family of MRMT solutions.

## 1. Data and desired velocities

Let f be the actual admissible holomorphic function in the disk, with
a critical point d that is neither a zero nor a 1-point. Choose a
closed disk D2 compactly contained in the disk, centered at d, with no
marked points and no other zero of f'. Choose a smaller concentric disk
D1, and a real smooth cutoff χ equal to one on a neighborhood of D1
and zero outside the interior of D2. The support K of its derivatives
is contained in a compact annulus away from d, and can be chosen away
from 0 (if d≠0, choose D2 avoiding 0). For arbitrary c∈C put

P(z)=c/(z-d), A(z)=∂bar(χP) on the transition, zero elsewhere,
V(z)=(χ(z)-1)P(z)+conj(c) z³/(1-z conj(d))+a-conj(a)z²+i b z,

where a∈C and b∈R. The first term is identically zero near d, so V
is smooth on a neighborhood of the closed disk. V is holomorphic
away from K and satisfies ∂bar V=A. On the unit circle V=-z² conj V:
indeed χ=0 there and the reflected term is z² conj P(z); the
automorphism generator obeys the same tangent identity. Hence
Re(conj(z)V(z))=0 on the circle. At every mark p,

V(p)=-c/(p-d)+conj(c) p³/(1-p conj(d))+a-conj(a)p²+i b p.

These are precisely the velocities needed in the R66 stationarity
argument, for all choices of c,a,b.

## 2. First perform a genuine disk flow

Extend V smoothly to the plane, agreeing with V on a neighborhood of
the closed disk; choose compact support for the extension. Let θ_t be
its real-time flow. Standard ODE existence, uniqueness and smooth
dependence give global smooth diffeomorphisms for small real t,
θ_0=id, θ_t=id+t V+O(t²) in C¹ on the closed disk. The error is
uniform there (differentiate the ODE in space; all first and second
derivatives of the extension are bounded on a compact neighborhood).
Tangency and ODE uniqueness imply θ_t(S¹)=S¹ and θ_t(D)=D.
In particular its inverse exists and is smooth.

Choose a compact neighborhood K' of K contained in the unmarked
critical-free annulus, disjoint from 0, with positive distance from its
boundary to K. For small |t| the trajectories of all z outside K'
stay away from K, because displacement is uniformly O(|t|).
The flow is holomorphic locally there: the real spatial derivative
solves the variational ODE and its complex-antilinear part is zero
when the trajectory lies in a region where ∂bar V=0. Thus
∂bar θ_t=0 outside K', and ∂θ_t is nonzero everywhere for small t.
On the whole disk the C¹ expansion gives

μ(θ_t)= (t A+O(t²))/(1+t ∂V+O(t²))=t A+O(t²),

uniformly. No assertion about holomorphic extension of f to the unit
circle is used.

## 3. Surgery and cancellation to second order

Define g_t=f+t χ f' P, with the removable value at d. The perturbation
is smooth and supported in D2; it is holomorphic away from K.
Since f and f-1 have positive minima in modulus on D2, small t
preserves the entire zero and 1-fibre, with local orders unchanged.
In particular g_t=f on a neighborhood of every marked point.

On K' the derivative f' is bounded away from zero. There

∂bar g_t=t f' A,
∂g_t=f'+t ∂(χ f'P),

so μ(g_t)=t A+O(t²) uniformly on K'. Off K' it is holomorphic,
and its Beltrami coefficient can be defined as zero even at a
critical point.

Set h_t=g_t∘θ_t^{-1} on D. On θ_t(K') its derivatives are continuous,
and ∂h_t is nonzero for small t by the chain rule, since f' is
bounded away from zero on K'. Off θ_t(K') both θ_t^{-1} and g_t
are locally holomorphic; define μ(h_t)=0 there. To see the precise
cancellation, set at a point z of K',

α=∂θ_t(z), β=∂bar θ_t(z), x=∂h_t(θ_t z),
y=∂bar h_t(θ_t z), u=μ(g_t)(z), v=μ(θ_t)(z).

The chain rule gives ∂g_t=xα+y conj β and
∂bar g_t=xβ+y conj α. Subtract u times the first equation from
the second. Since β=vα, it yields

y conj α (1-u conj v)=xα (u-v).

Consequently
|μ(h_t)(θ_t z)|=|u-v|/|1-u conj v|=O(t²),

since both u and v are O(t), and their first-order terms are the
same A. Thus μ(h_t) is smooth, compactly supported in a fixed
subset of D away from 0, with uniform norm O(t²). Smoothness
across the chosen annulus boundary follows from vanishing on a
neighborhood of that boundary. This calculation avoids
differentiating a family of quasiconformal solutions.

## 4. Correct the second-order error

Reflect μ(h_t) across S¹ with J(z)=1/conj z:
ν_t(z)=(z/conj z)² conj(μ(h_t)(Jz)) outside, equal to μ(h_t)
inside. It is smooth, vanishes in a neighborhood of S¹ and of 0,
and has support in a fixed compact subset of C. Its sup norm
is O(t²).

Fix p>2 for which the Beurling transform B is bounded on L^p.
For small t the principal solution of ν_t has representation
Ψ_t(z)=z+C(k_t)(z), k_t=(I-ν_t B)^(-1)ν_t, with
||k_t||_p ≤ ||ν_t||_p/(1-||ν_t||∞ ||B||) = O(t²).
The L^p norm of ν_t is O(t²) because of its fixed compact support;
k_t is supported there too by its fixed-point equation.
For p>2 the Cauchy-transform estimate on a fixed support,
obtained by Hölder against 1/|z-w|, gives uniformly on C
|Ψ_t(z)-z|=O(t²). The estimate is independent of t.

Normalize η_t=(Ψ_t-Ψ_t(0))/(Ψ_t(1)-Ψ_t(0)). The denominator is
1+O(t²), so η_t(z)=z+O(t²) uniformly on the closed disk (uniform
control on the entire plane is not asserted after affine normalization).
The reflected coefficient is invariant under the circle-reflection
pullback. The map J∘η_t∘J has the same Beltrami coefficient and
fixes 0,1,∞, with removable interpretation at these points.
Uniqueness of the normalized solution implies η_t commutes with J.
It takes the circle to itself and, since it fixes 0, maps D onto D.

Smooth MRMT gives a C¹ diffeomorphism with nonzero complex derivative
for this smooth compact coefficient; alternatively use the measurable
Riemann mapping theorem and local Stoilow factorization. The latter
only needs h_t to be quasiregular locally; near a critical point it
is already holomorphic. Because h_t and η_t have identical Beltrami
coefficients in D, f_t=h_t∘η_t^{-1} is holomorphic on D. The mark
set is exactly η_t(θ_t(p)) for p a mark of f. Near the marks both
coordinates are conformal (their Beltrami coefficients vanish);
g_t=f there. Hence the actual local orders are preserved.

Finally η_t(θ_t(p))=p+t V(p)+O(t²). The correction η_t changes
no first-order marked velocity. If all active marked radial velocities
are negative, small positive t reduces the maximal radius; inactive
marks stay strictly inside by continuity and finiteness. Thus the
same finite separation, stationary equation and G1 contradiction
in R66 §9 follow for an actual extremal.

## 5. Formalization boundary

The prior R71 transport theorem is kernel-checked for an actual
suitable straightening. R80SecondOrder.lean records algebraic
cancellation and quantitative normalization/velocity transfer.
Still required in Lean: construct the smooth disk flow and its C¹
expansion; compact smooth surgery with support control; reflection
and normalized MRMT uniqueness on the actual disk; invoke the
pinned principal-solution support and Cauchy estimates uniformly
for the varying coefficients. These are explicit remaining
obligations, not premises silently accepted as the conjecture.
This route removes the need to identify the derivative of the
principal solution with a particular reflected vector field.

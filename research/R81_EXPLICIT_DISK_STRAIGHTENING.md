# R81 — explicit first-order disk coordinate and reflected correction

This is a classical realization of the deformation, replacing the ODE
step of R80. It is not a claim that the global Goldberg conjecture or
the complete Lean development is verified.

## 1. Remove the flow-existence dependency

Use the surgery g_t and smooth field V from R80 §1. The derivative
support K is compact in the disk and avoids 0. V is holomorphic near
0 and near the unit circle. Write a=V(0) and subtract the holomorphic
disk-automorphism vector field X_a(z)=a-conj(a)z²:

    V0(z)=V(z)-X_a(z).

Then V0(0)=0, ∂bar V0=A, and V0 is tangent on the circle. Define W=V0/z
off 0 and extend holomorphically at 0 with W(0)=V0'(0). W is smooth
on a neighborhood of the closed disk and holomorphic off K.
On |z|=1, W(z) is purely imaginary.

For real t sufficiently small, define the exact map

    θ_t(z)=z (1+t W(z)/2)/(1-t W(z)/2).

Its denominator is uniformly nonzero on the closed disk and a fixed
neighborhood. On the circle the numerator and denominator have
the same modulus, so |θ_t(z)|=1, exactly for every small t.

The identity θ_t-z=t V0/(1-tW/2) gives θ_t=id+tV0+O(t²) in C¹
uniformly on the closed disk, since W and its first derivatives
are bounded. It is holomorphic off K (including near 0 and S¹).
To obtain a global smooth diffeomorphism, extend the displacement
θ_t-id by multiplying it by a fixed smooth cutoff equal to 1 on a
neighborhood of the closed disk and supported in the neighborhood
where the rational formula is defined. The resulting global map
is id+E_t with Lip(E_t)=O(|t|)<1. Injectivity follows from
|x+E_t(x)-y-E_t(y)|≥(1-Lip(E_t))|x-y|. For every target w, the map
x↦w-E_t(x) is a contraction of the complete plane, so it has a
unique fixed point: the map is surjective. Its derivative is invertible
by the Neumann series and its inverse is smooth by the inverse
function theorem.

On S¹ its restriction is a continuous injection into S¹. It is
onto (invariance of domain on the circle, or the elementary
circle-homeomorphism argument). Because θ_t(0)=0, the resulting
homeomorphism takes the bounded component D of C\S¹ onto itself.
This establishes an actual disk coordinate, without a smooth-flow
theorem or a parameter-dependent ODE solution. The global cutoff
outside the disk plays no role in the subsequent surgery.

## 2. Straighten the actual error, not an assumed first-order family

Use h_t=g_t∘θ_t^{-1} in D. R80 §3 gives a smooth compactly supported
coefficient μ_t with ||μ_t||∞≤C t² on a fixed compact subset of D
away from 0. The explicit θ is holomorphic off K, so one can take
the support of μ_t inside θ_t(K) (or a fixed compact neighborhood).
The actual zero and one fibres of g_t are unchanged, since
the perturbation is supported in D2 and the compact set D2
avoids both fibres. The f'P singularity at d is removable.

Reflect μ_t by J(z)=1/conj z for z≠0 and use the smooth compact
coefficient ν_t on the plane described in R80 §4.
The essential bound remains ≤C t², since the reflected factor
(z/conj z)² has modulus one. Choose a fixed support radius and
k<1 before taking t small. The principal solution Ψ_t exists
and its displacement satisfies sup_z|Ψ_t(z)-z|≤L C t² by the
linear bound derived from the Neumann fixed point at a fixed
exponent p>2. This does not require differentiating Ψ_t in t.

The normalized η_t=(Ψ_t-Ψ_t(0))/(Ψ_t(1)-Ψ_t(0)) is a smooth
plane homeomorphism fixing 0 and 1, with invertible real derivative.
Its Beltrami coefficient remains ν_t (postcomposition is affine
holomorphic). Uniformly for |z|≤1, η_t(z)=z+O(t²).

## 3. Reflection uniqueness by a punctured-plane argument

This avoids invoking a separate quasiconformal reflection theorem
on the sphere. Put η*_t=J∘η_t∘J off 0 and η*_t(0)=0.
The normalized affine asymptotic of Ψ_t at infinity implies
η_t(z)=Az+B+o(1), A≠0, so η*_t is continuous at 0 and tends to
infinity as z tends to infinity (use continuity and injectivity
of η_t at 0). It is bijective, as J is an involution on C* and
η_t fixes 0. Off 0 it is a smooth diffeomorphism.

For z≠0 let j=-1/conj(z)² be the anti-holomorphic derivative
of J at z. Write α=∂η_t(Jz), β=∂bar η_t(Jz), and
l=-1/conj(η_t(Jz))². The Wirtinger chain rule gives

    ∂η*_t(z)=l conj(α) conj(j),
    ∂bar η*_t(z)=l conj(β) j.

Hence its coefficient is
conj(ν_t(Jz)) (z/conj z)²=ν_t(z). This is true on all C*,
including S¹ because the reflected coefficient vanishes nearby.

The map Q=η*_t∘η_t^{-1} is continuous on C, injective, and
holomorphic off 0 by smooth Beltrami cancellation (the common
coefficient has norm <1 and ∂η_t never vanishes). By the removable
singularity theorem Q is entire, hence affine by the standard
entire-injective theorem. Since it fixes 0 and 1 it is the identity.
Therefore η_t commutes with J. The fixed set of J in C* is S¹,
and η_t, as a homeomorphism fixing 0, carries D onto D.

The resulting f_t=h_t∘η_t^{-1} is holomorphic on the original
disk by actual straightening; there is no extension assumption
on f at S¹.

## 4. Recover arbitrary desired automorphism velocity and all marks

For small real t, the disk automorphism

    M_t(w)=(w+t a)/(1+t conj(a)w)

has velocity X_a(w)=a-conj(a)w². Its inverse is M_{-t}.
Set e_t=M_t∘η_t∘θ_t on D and F_t=f_t∘M_t^{-1}.
Then F_t∘e_t=g_t, exactly. Near every original mark the three
coordinate changes are conformal (their Beltrami coefficients
vanish there), so multiplicity is preserved. The image of each
mark p is

    e_t(p)=p+t(V0(p)+X_a(p))+O(t²)=p+tV(p)+O(t²).

As the marks are finite, the error is uniform over them.
This yields the actual admissible competitor and the original
radial stationarity equation for every chosen field V. In particular
if all active radial velocities are strictly negative then
small positive t contradicts minimality.

## 5. Remaining kernel dependencies

Classical realization above uses the standard smooth MRMT
existence, quantitative Neumann bound, chain rule and elementary
homeomorphism/topology facts, not an additional conjectural
stationarity assumption. The Lean source still needs:
- smooth compact cutoff and removable surgery, with uniform C¹ bounds;
- the explicit rational θ as a global small-Lipschitz perturbation,
  disk preservation and quantitative μ_t;
- reflected coefficient smoothness and support, reflected
  transition at 0 and affine normalization;
- assembly with the actual Configuration, G1 estimate and
  the remaining global monodromy and attainment proofs.

ActualSmoothStraighten.lean and PrincipalLinearDisplacement.lean
formalize the central principal-solution application and its bound,
pending strict compilation. R81ExplicitCoordinate.lean provides
the exact disk-boundary algebra. None of these source edits is
a verified unconditional final theorem.

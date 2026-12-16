# R91 — actual deformation by a smooth flow and a second-order Beltrami correction

**Status:** classical proof of the realization step in R17 §5, using standard smooth ODE theory and the compact-support principal Beltrami solution estimate already developed in R81. This avoids differentiating any parameterized MRMT solution. It is not a kernel-checked proof of the full variation or of A₂=μ. The other analytic inputs of the manuscript remain subject to audit.

## 1. Local surgery and its actual coefficient

Let f be admissible on the unit disk D and let d∈D be an unmarked critical point. Let S be the finite union of its zero and one fibres. The function f is nonconstant. Choose a closed disk K about d in D, disjoint from S, containing no other zero of f'. If d≠0, choose it disjoint from 0 as well. Choose a smooth real cutoff χ supported in the interior of K and identically 1 on a smaller disk about d. Choose a compact annulus J in the interior of K, avoiding d, whose interior contains supp(dχ). All choices are possible by isolatedness of the zeros of f' and finiteness of S.

For c∈C put P(z)=c/(z-d), and g_t=f+tχ f'P, t real. At d interpret f'P by its removable extension; χ=1 there, so g_t is holomorphic near d. Outside J, χ is locally constant and g_t is holomorphic. On J, f' has positive minimum modulus, so g_{t,z} does not vanish there for sufficiently small |t|. Define A=∂̄(χP) on J and zero elsewhere, and B=(∂(χ f'P))/f' on J. Then on J,

g_{t,bar z}=t f' A,     g_{t,z}=f'(1+tB).

Set μ_t=t A/(1+tB) on J and zero elsewhere. The definitions patch smoothly: A vanishes on a neighborhood of the boundary of J. The identity g_{t,bar z}=μ_t g_{t,z} holds everywhere on D, including critical points outside J, without dividing by the possibly zero derivative there. A and B are bounded on J. If |t| sup_J|B|≤1/2, then

||μ_t-tA||∞ ≤ 2 sup_J|A| sup_J|B| t².

The perturbation χ f'P is continuous with compact support K, where min(|f|,|f-1|) has positive minimum. Thus for small |t| the fibres g_t^{-1}(0), g_t^{-1}(1) in D are exactly S with the original labels, and g_t=f on a neighborhood of each mark. The local holomorphic orders at the marks have not changed. This does not require a positive boundary margin for f at 0 or 1.

## 2. An actual disk-preserving preliminary coordinate

For any a,c∈C define on a neighborhood of the closed disk

V(z)=(χ(z)-1)c/(z-d) + conjugate(c) z³/(1-conjugate(d)z)
     + a-conjugate(a)z².

The first term is identically zero near d; the second is holomorphic on a neighborhood of the closed disk because |d|<1. Hence V is smooth there. Its nonholomorphic derivative is exactly ∂̄V=A. On the unit circle χ=0 and the second term is z² conjugate(P(z)); therefore Re(conjugate(z)V(z))=0. The automorphism term is tangent there as well.

Extend V to a globally smooth compactly supported vector field by multiplying on a larger disk by a smooth cutoff equal to 1 on a neighborhood of the closed unit disk, and extending by zero. Let θ_t be its time-t flow on the plane. Standard smooth ODE existence, uniqueness and smooth dependence give a global smooth diffeomorphism with inverse θ_{-t}. Since V is tangent to the circle, uniqueness of ODE solutions on the circle implies θ_t(S¹)=S¹. Continuity and invertibility imply θ_t(D)=D (the bounded connected complementary component maps to the bounded component).

Choose an open neighborhood J' of J with compact closure in D avoiding 0 and S. This is possible even for d=0 because J is separated from d. Uniform convergence θ_t→id on the closed disk and flow continuity ensure that trajectories starting outside J' remain outside J for sufficiently small |t|. The complex variational ODE
d/dt (∂̄θ_t)(z) = V_z(θ_t(z)) (∂̄θ_t)(z)
                    + V_bar z(θ_t(z)) conjugate((∂θ_t)(z))
has zero initial value. Outside J', its second summand vanishes along the trajectory, hence ∂̄θ_t=0 there. Thus θ_t and its inverse are locally holomorphic near the marked points, near the origin (after shrinking neighborhoods), and in a collar of the circle. Their holomorphic derivatives there are nonzero since they are real diffeomorphisms.

Smooth dependence and Taylor's formula on the compact closed disk give, uniformly in z with |z|≤1,

θ_t(z)=z+tV(z)+O(t²),
θ_{t,z}(z)=1+tV_z(z)+O(t²),
θ_{t,bar z}(z)=tA(z)+O(t²).

The constants depend on the fixed f,d,a,c,χ, not on t. In particular θ_{t,z} is uniformly bounded away from zero. Let v_t=θ_{t,bar z}/θ_{t,z}. It is smooth, vanishes outside J', and satisfies ||v_t-tA||∞=O(t²). We have ||μ_t||∞,||v_t||∞=O(|t|).

## 3. Exact residual coefficient, including critical points

Set G_t=g_t∘θ_t^{-1} on D. For z∈D write α=θ_{t,z}(z), v=v_t(z), u=μ_t(z), x=G_{t,z}(θ_t(z)), y=G_{t,bar z}(θ_t(z)). The Wirtinger chain rule and the actual equation for g_t imply

x v α+y conjugate(α)=u(x α+y conjugate(v α)),
y conjugate(α)(1-u conjugate(v))=x α(u-v).

For small |t|, α≠0 and |u v|≤1/2. Define
ν_t(θ_t(z))=(α/conjugate(α)) (u-v)/(1-u conjugate(v)).
This is smooth and satisfies the actual equation G_{t,bar z}=ν_t G_{t,z} even when x=0. No division by the derivative of G_t has been used. Its norm is at most 2||μ_t-v_t||∞=O(t²). Its support is contained in θ_t(closure(J')), hence for all small t in a fixed compact subset of D avoiding 0 and the moving marks. In detail the positive distances from closure(J') to {0}, S, and ∂D, and uniform θ_t→id, give fixed 0<b_0<b_1<1 such that support is in b_0≤|w|≤b_1. It is identically zero near each θ_t(p), p∈S. Extend it by zero to the plane; this extension is smooth because it vanishes in a collar of ∂D.

## 4. Correct the residual without differentiating Beltrami solutions

Reflect ν_t across the unit circle by the usual invariant Beltrami rule. It vanishes near 0 and the circle, so the extension is smooth, supported in a fixed annulus in the plane, with the same sup norm. Solve the reflected equation by its principal solution and normalize it to fix 0,1. The uniqueness of the normalized solution and reflection symmetry imply that this map e_t preserves D. The normalized principal solution estimate is

sup_{|w|≤1}|e_t(w)-w|≤C||ν_t||∞=O(t²).

For completeness, the classical estimate follows by choosing p>2 and a fixed k<1 with k||Beurling||_{L^p→L^p}<1; for sufficiently small t, the compactly supported fixed point h=ν_t+ν_t B h satisfies ||h||_p≤(1-k||B||_p)^(-1)||ν_t||_p=O(t²). Its support lies in the same fixed ball. The Cauchy transform is uniformly bounded by C_p,R||h||_p, by Hölder (the kernel 1/z has locally integrable conjugate exponent p/(p-1)<2). The principal solution w+C h(w) is therefore O(t²) from identity uniformly. The affine normalization fixing 0 and 1 changes that bound by only a constant factor. The reflected coefficients have a fixed dilatation bound for all sufficiently small t. These are precisely the analytic inputs of PrincipalLinearDisplacement.lean, DiskReflectionCorrection.lean and R82ReflectedCoefficient.lean.

By the smooth Beltrami theorem the correcting map is a smooth enough real diffeomorphism and has nonvanishing ∂ derivative. Near θ_t(p) the coefficient vanishes, so e_t and its inverse are locally conformal there. The chain rule cancels the shared Beltrami coefficient of G_t and e_t everywhere, giving holomorphic F_t=G_t∘e_t^{-1} on D. This uses no injectivity of G_t and includes its critical points. Define E_t=e_t∘θ_t, a self-homeomorphism of D. Its inverse is conformal near the images of every mark.

The labelled fibres of F_t are exactly E_t(f^{-1}(0)) and E_t(f^{-1}(1)). Since g_t=f near each original mark and E_t^{-1} is conformal near its image, their holomorphic orders are unchanged. Thus F_t is an actual admissible competitor for all sufficiently small |t|. For each marked p,

E_t(p)=p+tV(p)+O(t²),

uniformly over the finite set of marks, since θ_t maps D to D and the second correction has uniform displacement O(t²).

## 5. Consequence for the real minimizer

If f minimizes the enclosing radius r, with 0<r<1, then for every a,c∈C the realized velocity
V(p)=a-conjugate(a)p² - c/(p-d) + conjugate(c)p³/(1-conjugate(d)p)
cannot have strictly negative Re(conjugate(p)V(p)) at every active mark |p|=r. Otherwise the quadratic-error estimate gives strict inward motion at every active mark for small positive t, while the finitely many inactive marks stay inside r, yielding an admissible radius below r.

On active marks the radial velocity is exactly
Re[a(1-r²) conjugate(p) - c Q_p(d)],
Q_p(d)=conjugate(p)/(p-d) - r² conjugate(p)²/(1-d conjugate(p)).
Since 1-r²>0 and both a,c range freely, finite-dimensional separation gives a single set of nonnegative weights on active marks, of sum 1, with
Σ λ_p conjugate(p)=0,   Σ λ_p Q_p(d)=0.
This supplies the actual variational premise used in R17 §5 and R53StationaryAssembly, not an independent assumed family of velocities. The same proof allows d=0; the annulus avoids 0, and the smooth field is holomorphic near 0. No normalization of θ_t at 0 is required.

## Formal status and precise residual obligations

The classical realization proof above uses only the cited standard flow and smooth Beltrami results and the compactly supported estimate, not the desired stationarity or any conjectural analytic inequality. R91Residual.lean isolates the exact residual equation and pointwise bounds without the old nonzero assumption on the derivative of the transformed surgery. The smooth cutoff construction, uniform C¹ flow Taylor estimate and transport through the flow are still to be kernel checked. The independently reproducible algebra of the residual and reflected velocity is covered by check_r91_residual.py. Neither classical argument nor algebra replay is a substitute for kernel acceptance or independent review of the full manuscript.

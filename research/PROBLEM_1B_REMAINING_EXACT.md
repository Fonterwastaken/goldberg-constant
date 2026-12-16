# Remaining exact release obligations: bulk, boundary, critical points, series identity

Status: mathematical arguments consolidated; the exact three-declaration release gate remains closed. The code described below must be compiled and audited, not counted as verified merely because written.

## A. Leading limit and actual compiler blockers

Run 49788951259 (382e76edb4b8f2b3d6b73debc39c587ead69df23e87071d03767c102cc7d8c8d) successfully compiled the full global degeneration, diameter geometry, lower profile and lower geometry, stable zero and off-cusp phase-strip modules. The exact lower_inner declaration has standard dependencies; the lower compact root-exhaustion chain still had compiler errors. The sharp upper and lower assembly files failed; the final sharp and order-release files were consequently not imported.

The two upper arithmetic/elaboration errors were patched in a5a2ade72fdff650490fd634bde612cc2519cd5c53f0382ed90c4204a55f686e. The lower derivative, compact convergence, closed complement and continuous norm errors were patched in fc309e5ae89c9c8e2141a3e95bdcd2385794a0abd1b5c39fa2694e8dcb2f242f. Run 49790316117 checks these corrections and the inner-rigidity module.

## B. A finite-test uniqueness proof for the bulk profile

Let h be holomorphic on the unit disk, h(0)=1, Re h≥0, and Re h(x)≤(1−x)/(2x) for 0<x<1. Set F=(1−h)/(1+h), so F(0)=0, |F(z)|≤|z|. Write G=F/z, extended at zero, and p=|G(0)|≤1.

If p<1 then G maps into the open unit disk (otherwise equality in Schwarz forces F to be a rotation). Schwarz–Pick gives |G(x)|≤(p+x)/(1+px). The Cayley identity and triangle inequality give

    Re h(x)=(1−|F(x)|²)/|1+F(x)|²
       ≥ (1−|F(x)|)/(1+|F(x)|)
       ≥ (1−x²)/(1+2px+x²).

Together with the ray envelope this implies x²+2(1−p)x≤1. At x=(1+p)/2 the difference of the left side and 1 is (1−p)(1+3p)/4>0, contradiction. Thus p=1, and Schwarz equality gives F(z)=v z, |v|=1.

For such a rotation, the same ray envelope yields x²+2(1−Re v)x≤1. If Re v<1, put b=max(Re v,0)<1 and x=(1+b)/2. Replacing Re v by b weakens the inequality but again contradicts (1−b)(1+3b)>0. Hence v=1. In particular h=(1−z)/(1+z). This avoids a separate limiting argument at x=1.

For actual extremal sequences, holomorphic logarithms exist for the zero-free factors f_n(z)/z. Define h_n as in the release target. Global reciprocal smallness and L_n→∞ imply eventual positivity on each compact subdisk and h_n(0)=1. Schwarz applied to their Cayley transforms gives local uniform bounds, so every subsequence has a locally uniform holomorphic sublimit h with Re h≥0 and h(0)=1.

Use the diameter bound for fixed 0<c<x<1 and divide by δ_n L_n→π² to obtain limsup Re h_n(x)≤(1−c)(1−x)/(2(x−c)). Let c→0 to get the ray envelope. Every sublimit is the unique h above; Montel then gives convergence of the whole sequence.

Problem1bBulkUnique.lean, Problem1bBulkInputs.lean and Problem1bBulkConvergence.lean implement these steps. Compilation is required before claiming that they are certified.

## C. Boundary profile: control of the moving point, not just fixed compact convergence

For each fixed c∈(0,1), eventually the disk of diameter [c,1] excludes the inner 1-point and contains the simple outer one b_n=s_n. Let

    W_n(z)=(s_n−c)(1−z)/[(1−s_n)(z−c)],
    Q_n(z)=(1−W_n(z))/(1+W_n(z)).

By cyclic subordination there is ω_n:D→D fixing 0 with f_n=B_concrete∘ω_n∘Q_n on the diameter disk. Write ψ_n=ω_n/z with analytic extension. Fix x∈(c,1); q_n=Q_n(x) is real negative eventually and t_n=|q_n|→1. Bulk convergence and δ_n L_n→π² imply

    (1−t_n)log|B_concrete(ω_n(q_n))| → π² k_x,
    k_x=2(x−c)/[(1−c)(1+x)].

As x→1, k_x→1. The global growth bound implies limsup (1−|ω_n(q_n)|)/(1−t_n)≤1/k_x. If |ψ_n(0)|≤p<1 along a subsequence, Schwarz–Pick gives |ψ_n(q_n)|≤(p+t_n)/(1+pt_n) and hence the ratio has liminf≥2/(1+p). Choosing x near 1 contradicts this. Therefore |ψ_n(0)|→1.

Fix x with k_x>1/4. The certified phase-strip gap forces ω_n(q_n)→−1: otherwise extract a convergent subsequence in the closed disk, with non-pole limit. Interior limits contradict growing log modulus; a non-pole boundary limit contradicts the strict coefficient π²/4, since 1−|ω_n(q_n)|≥1−t_n.

It is not enough merely to know ψ_n converges to a rotation on fixed compact sets. The evaluation point q_n moves. The exact Schwarz–Pick identity supplies the missing control:

    |ψ_n(q_n)−ψ_n(0)|²
      ≤ t_n²/(1−t_n²) · (1−|ψ_n(q_n)|²) · (1−|ψ_n(0)|²).

The ratio bound above implies 1−|ψ_n(q_n)|²=O(1−t_n), because t_n→1 and |ω_n(q_n)|=t_n|ψ_n(q_n)|. The right side therefore tends to zero. Constant unit rotations, if present, satisfy this estimate directly. Thus ψ_n(0)→1 since ω_n(q_n)→−1 and q_n→−1. Applying the same Schwarz–Pick identity on a fixed compact disk gives ψ_n→1 locally uniformly, hence ω_n→id.

Finally, on any compact set in Re w>0, the points z=1−δ_n w belong to the diameter disk eventually: its exact condition is δ_n|w|²<(1−c)Re w. There W_n(1−δ_n w)=(s_n−c)w/(1−c−δ_n w)→w uniformly. Consequently

    f_n(1−δ_n w) → B_concrete((1−w)/(1+w))

locally uniformly in the right half-plane. Holomorphic derivative convergence at w=1 gives δ_n f_n'(b_n)→−8, because the concrete B derivative at zero is −16 and the Cayley derivative at 1 is −1/2.

These are the remaining exact boundary proof obligations. The concrete subordination and phase-strip inputs have passed component CI, but this sequence assembly is not yet a compiled Lean declaration.

## D. Critical-point rigidity follows from bulk convergence and stable zeros

The logarithmic-factor relation implies

    L_n f_n(w/L_n)/f_n'(0)=w exp(L_n(h_n(w/L_n)−1)).

Locally uniform bulk convergence gives h_n'→−2/(1+z)² locally uniformly by Cauchy. Since h_n(0)=1 eventually, integration along the segment [0,w/L_n] gives L_n(h_n(w/L_n)−1)→−2w uniformly on each fixed compact w-set. Thus the scaled functions converge to w exp(−2w), with their derivatives on compact sets by Cauchy.

The exact critical equation is f_n'(z)=exp(H_n(z))(1+z L_n h_n'(z)). For any R∈(0,1), the limit derivative of h_n is bounded away from zero on |z|≤R. Every critical point in that disk therefore satisfies |L_n z|≤C_R uniformly. On |w|≤C_R+1 the scaled derivative converges to exp(−2w)(1−2w), with its unique simple zero at 1/2. Simple-zero stability supplies exactly one simple critical point near 1/2, and a positive minimum on the compact complement excludes any other zero. The same chosen point works eventually for each R. This gives L_n c_n→1/2 and L_n f_n(c_n)/f_n'(0)→1/(2e). The inner derivative limit is handled separately by the new inner-rigidity module; the outer derivative limit follows from C.

No critical_final declaration has yet been compiled. It must include all components of the original target, including second derivative nonvanishing.

## E. Exact identity of the two modular profiles

The original release target specifies B_series(q)=exp(−16∑_{k odd≥1} q^k/[k(1−q^{2k})]). The actual formal covering defines B_concrete=1−λ. For |q|<1 the classical theta identity and Jacobi triple product give

    1−λ = (θ₄/θ₃)^4
        = ∏_{j≥1} ((1−q^{2j−1})/(1+q^{2j−1}))^8.

The logarithms normalized at q=0 satisfy Log(1−u)−Log(1+u)=−2∑_{k odd≥1}u^k/k. For |q|≤ρ<1 the double series is absolutely and uniformly convergent: the absolute sum is bounded by

    ∑_{k odd≥1} ρ^k/[k(1−ρ^{2k})] ≤ (1−ρ²)^{-1}∑_{k≥1}ρ^k.

Thus swapping the sums and summing the geometric series gives the exact exponent −16∑_{k odd≥1}q^k/[k(1−q^{2k})]. Exponentiation proves equality throughout the disk, including q=0. This classical identity is not a new research claim.

Formalization still requires the theta product ratio (no corresponding theorem has been located in the pinned Mathlib), convergence/rearrangement and exponentiation of the sums. The sharp leading-limit theorem itself is independent of this bridge; the original boundary-profile release statement is not. Do not silently substitute a different definition of B or weaken the target.

## F. Release policy

The release script remains fail-closed. No announcement until the original sharp_final, rigidity_final and critical_final are certified with only standard axioms in a reproducible common toolchain, and the paper statements match those declarations. Independent review and priority checking follow mathematical completion, as requested. None has been performed here.

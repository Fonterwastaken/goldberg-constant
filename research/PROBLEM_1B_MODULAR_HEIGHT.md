# Global modular estimates without an infinite product

Status: elementary analytic argument; the corresponding Lean modules are being checked separately. No new priority claim. This note simplifies the modular part of Theorems A and B in PROBLEM_1B_SHARP.md.

Let λ be the classical modular lambda and B(q)=1−λ(τ), q=exp(πiτ), with B(0)=1. Use the already certified properties of the actual function in Problem1bModular.lean and the classical transformations. The following proofs concern that function, not an arbitrary abstract majorant.

## 1. Invariant logarithmic height

For u∉{0,1} put a=log|u|, b=log|1−u|, and

    H(u)=max(|a|,|b|,|a−b|).

Under u↦1−u, (a,b) becomes (b,a). Under u↦u/(u−1), (a,b) becomes (a−b,−b). In both cases the three absolute values are permuted. Hence H(λ(γτ))=H(λ(τ)) for every γ∈SL₂(Z), since S,T generate the group.

On the ordinary closed fundamental domain choose Y≥1 such that exp(−πY)≤1/512. For y=Im τ≥Y, the certified cusp estimate gives

    8 exp(−πy) ≤ |λ(τ)| ≤ 24 exp(−πy) ≤ 1/2.

It follows that |log|λ(τ)||≤πy and 1/2≤|1−λ(τ)|≤3/2, so H(λ(τ))≤πy+log 2. On the truncated fundamental domain y≤Y the height is continuous because λ omits 0 and 1. Compactness supplies a finite maximum there. Thus for an absolute C≥0,

    H(λ(τ))≤π Im τ+C   on the ordinary fundamental domain.

For arbitrary τ=x+iy choose γ sending τ into that domain. Its bottom row (c,d) consists of integers, with gcd(c,d)=1. The imaginary part satisfies

    Im(γτ)=y/|cτ+d|² ≤ max(y,1/y).

If c=0, |d|=1; otherwise |c|≥1 and |cτ+d|²≥c² y². Therefore H(λ(τ))≤π max(y,1/y)+C.

For y≤1/2, log|B(q)|≤H(λ(τ))≤π/y+C. Since −log|q|=πy≥1−|q|, we obtain log|B(q)|≤π²/(1−|q|)+C. For y≥1/2, q lies in the compact disk |q|≤exp(−π/2) on which B is holomorphic, and hence bounded. Enlarging C proves

    log|B(q)| ≤ π²/(1−|q|)+C     (|q|<1).

This is exactly the upper estimate used in Theorem A. The invariant-height route does not require the Jacobi product identity or a computation of six cosets.

## 2. Phase gap without parity enumeration

For any sequence q_n→ζ≠−1 on the circle, choose τ_n=x_n+i y_n with x_n∈[−1,1], y_n>0, q_n=exp(πiτ_n). Passing to a subsequence, x_n→x with exp(πix)=ζ, y_n→0. Choose reducing matrices γ_n with τ'_n=γ_nτ_n in the ordinary fundamental domain, so Im τ'_n≥1/2. If c_n=0 this contradicts y_n→0. For |c_n|≥2, the preceding argument gives

    log|B(q_n)|≤π/(4y_n)+C,
    limsup (1−|q_n|)log|B(q_n)|≤π²/4.

If |c_n|=1 on a subsequence, the inequality |c_nτ_n+d_n|²≤2y_n implies that d_n is bounded and x is an integer. Since ζ≠−1, necessarily ζ=1 and x=0, hence d_n=0 eventually on that subsequence. Then Im(−1/τ_n)=Im τ'_n≥1/2. But B(q_n)=1−λ(τ_n)=λ(−1/τ_n). The function λ is uniformly bounded on Im τ≥1/2: its q-disk extension is holomorphic on |q|<1, and the strip corresponds to the compact disk |q|≤exp(−π/2). Thus this subsequence has normalized limsup at most zero. Splitting every sequence into these cases proves

    limsup (1−|q_n|)log|B(q_n)|≤π²/4     if ζ≠−1.

This weaker gap than the parity-based π²/9 is already sufficient for the boundary-layer rigidity argument (choose k_x>1/4). It avoids the parity classification of modular matrices altogether.

## 3. Uniform tangential cusp growth from a first-order logarithm bound

Put Q(T)=(1−T)/(1+T), Re T>0, and let u=−2/(T+1), so −Q(T)=1+u. If |T+1|≥8, then |u|≤1/4. The convergent principal-log expansion (or Mathlib's quantitative log bound) gives

    |log(1+u)−u| ≤ |u|²/[2(1−|u|)] ≤ |u|².

Consequently |log(1+u)|≥|u|/2, and

    |1/log(1+u)−1/u|≤2.

Let τ=log(1+u)/(πi), with Im τ>0 since |1+u|=|(T−1)/(T+1)|<1. Then exp(πi(τ+1))=Q(T) and

    −1/τ = −πi/log(1+u),
    −πi/u = πi(T+1)/2.

It follows that

    |Im(−1/τ)−(π/2)Re T| ≤ 3π.

By the cusp inversion formula B(Q(T))=1/λ(−1/τ). For Re T sufficiently large, Im(−1/τ) is uniformly large and the two-sided logarithmic cusp bounds apply. Therefore for absolute R,C>0,

    |log|B(Q(T))|−(π²/2)Re T|≤C    (Re T≥R).

Unlike a radial-only limit, this controls every approach in that half-plane, including arbitrarily large imaginary parts. The O(1) remainder is sufficient: for T(w)=w+β+ε log(1+w) on Re w≥0 with β,ε>0, Re T(w)→∞ uniformly as |w|→∞, hence |B(Q(T(w)))|→∞ uniformly. On the positive real axis T(s)/s→1, giving log|B(Q(T(s)))|/s→π²/2. This supplies both growth requirements for the two-point lower construction in Theorem A.

The proof avoids the previously used cubic Taylor remainder and does not rely on an unproved bound for tangential approaches.

## 4. Formalization scope

Problem1bGlobalGrowth.lean implements §§1 and the concrete global q bound. Problem1bCuspGrowth.lean implements §3 with an explicit bounded error. The final phase-gap theorem and the assembly of these ingredients with actual admissible sequences are not yet certified. Neither this note nor a green check on a helper theorem constitutes a Lean proof of SharpLimit, Rigidity or CriticalRigidity.

# Global degeneration without moving-puncture normal-family analysis

Status: self-contained mathematical argument using classical covering and Schwarz–Pick. New Lean source modules implement the main uniform estimates; compilation is pending. This is not a certificate of the final sharp asymptotic.

## 1. Uniform Schottky estimate

For every M≥0 there is C(M) such that a holomorphic f:D→C minus {0,1} satisfying |f(0)|≤M has |f(z)|≤C(M) on |z|≤1/2.

Proof: first restrict f(0) to a compact L contained in C minus {0,1}. By the compact-section lemma for the universal modular cover λ:D→C minus {0,1} (using its disk coordinate), choose the lift F so that F(0) lies in a fixed compact subset of D, say |F(0)|≤k<1. Schwarz–Pick gives for |z|≤1/2,

    |F(z)-F(0)| ≤ (1/2)|1-conj(F(0))F(z)|.

The identity

    |1-conj(v)u|²-|u-v|²=(1-|u|²)(1-|v|²)

and |1-conj(v)u|≥1-k imply 1-|F(z)|²≥(3/4)(1-k)². Hence F maps the half disk into a fixed compact subdisk of D. The continuous covering function λ is bounded there.

For general bounded f(0), take L={u: |u|≤max(M,1), |u|≥1/4, |1-u|≥1/4}. If f(0)∈L, use the preceding bound D_L. Otherwise, either g=f or g=1-f has |g(0)|<1/4. Because g is zero-free on D it admits a holomorphic square root s; m=(1+s)/2 omits 0 and 1 and satisfies |m(0)|≤3/4, |m(0)|≥1/4 and |1-m(0)|≥1/4. Thus m(0)∈L and |m(z)|≤D_L for |z|≤1/2. Then |g(z)|≤(2D_L+1)². In either case |f(z)|≤max(D_L,1+(2D_L+1)²). Affine normalization gives the corresponding bound on the closed half of any disk, independent of its center and radius.

## 2. Compact propagation, including a moving basepoint

Let U be open and connected, K⊂U compact. A family of holomorphic functions U→C minus {0,1}, uniformly bounded at one fixed c∈U, is locally uniformly bounded throughout U. Indeed let E be the set of points with a uniform pointwise bound. The disk Schottky estimate shows E is relatively open. If x∈U∩closure E, choose a ball B(x,R)⊂U and y∈E with |y-x|<R/4. Apply the estimate to B(y,R/2)⊂U at x. It follows x∈E, so E=U. A finite subcover of local bounded neighborhoods gives uniform boundedness on K.

In fact for each M≥0 there is a uniform bound C(U,K,M) on K for every omitted-value f having at least one p∈K with |f(p)|≤M. If false, take f_n and p_n,z_n∈K with |f_n(p_n)|≤M, |f_n(z_n)|>n. Pass to p_n→p∈K. A fixed sufficiently small disk centered at p_n contains p in its half disk and lies in U for all sufficiently large n. The disk estimate therefore bounds f_n(p) uniformly along this subsequence. The preceding fixed-point argument gives a uniform bound on K, contradiction.

## 3. Global uniform reciprocal smallness

Let f be holomorphic on D with unique simple zero at 0 and with its entire 1-fibre contained in {a,b}; a=b is allowed. Put g=z/f(z), extended at 0 by 1/f'(0). For every fixed 0<r<1 and e>0 there exists D(r,e)<∞ such that

    |f'(0)|>D(r,e)  ⇒  sup_{|z|≤r}|g(z)|≤e.

Proof: set d=(1-r)/8 and R_i=r+2id for i=1,2,3. Let U_i be the union of balls of radius d/2 centered on the circle |z|=R_i. Each U_i is open, connected, contained in D minus {0}, and lies in R_i-d/2<|z|<R_i+d/2. Thus the three sets are pairwise disjoint; at least one excludes both a,b. On that set f omits 0 and 1.

Apply §2 to U_i and K_i={|z|=R_i} with M=1/e. If some point on K_i has |f(z)|≤M, then |f|≤C_i everywhere on K_i; Cauchy's derivative estimate gives |f'(0)|≤C_i/R_i. Set D(r,e)=max_i C_i/R_i, using nonnegative C_i. If |f'(0)|>D(r,e), on whichever circle is free we must have |f|>1/e everywhere. Consequently |g|=R_i/|f|<e on K_i (as R_i<1). The maximum principle for g extends the bound to the entire closed R_i-disk, in particular the closed r-disk.

This is a uniform statement for all admissible functions, with no selected subsequences of moving 1-point locations.

## 4. Consequences for the main manuscript

If |f_n'(0)|→∞, the previous statement gives g_n→0 locally uniformly on D, and Cauchy gives g_n'→0 on compact subdisks. On any closed disk of fixed radius r∈(0,1), g_n is eventually a strict contraction into its interior. Since it is zero-free, fixed points correspond exactly to f_n=1; the fixed point is simple because (f_n−1)=(z−g_n)/g_n. Therefore the nearer 1-point tends to 0 and the other tends to the boundary, with both simple for sufficiently large n. Also f_n→∞ locally uniformly on D minus {0}. The proof of the uniform derivative bound for radius-constrained classes follows immediately: take a fixed larger subdisk containing both points; divergence of derivatives would force exactly one point there.

This replaces the normal-family argument for the derivative-divergent direction of degeneration used in the sharp upper bound and the rigidity proofs. Attainment of M(r), or the reverse implication from a_n→0 to derivative divergence, can be proved by the original Montel argument or separately; they are not required for the leading asymptotic because one can take approximate maximizers.

## 5. Formalization ledger

- Problem1bSchottky.lean: lift half-disk bound, compact section bound, Schottky with bounded center.
- Problem1bSchottkyPropagation.lean: affine normalization, pointwise and compact propagation, moving basepoint bound, Cauchy large-circle lemma.
- Problem1bGlobalDegeneration.lean: three disjoint circle tubes and uniform global reciprocal smallness for actual holomorphic f,g with f(z)g(z)=z and exhaustive two-point 1-fibre.
- Existing green Problem1bDegeneration.lean (v4.19) proves the exact contraction/root-count step from smallness. The new global theorem uses v4.33; the remaining integration must connect it to the common factorization model and the corresponding contraction theorem in the same toolchain.

New code has been submitted to the consolidated modular CI, not yet reported as green. No final asymptotic theorem or independent scientific novelty is claimed at this checkpoint.

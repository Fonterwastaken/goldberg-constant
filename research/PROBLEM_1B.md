# Historical Goldberg problem 1b (2015)

**Scope:** independent of the A₂ conjecture. This branch does not modify the A₂ proof, its gate or its conclusions.

## Source and priority

A. Eremenko, *Goldberg's constant and its relatives*, dated April 4, 2015, p. 1:
https://www.math.purdue.edu/~eremenko/dvi/goldconst.pdf

The rendered first page asks for the maximal modulus of the derivative at zero of a holomorphic function in the open unit disk with exactly one simple zero at zero and exactly two 1-points counted with multiplicity. On 2026-12-16 the retrieved textual representation of that URL was dated October 16, 2026 and omitted 1a/1b; the rendered page still displayed the 2015 version. This is inconsistent retrieval, not proof of when or why a revision occurred. No scientific priority or current open-problem status is claimed.

## Theorem

The derivative is unbounded, even among real quadratic polynomials with two distinct simple 1-points and no additional zero in the closed disk.

For any 0 < e < 1/2 set a=e, b=1-e/2, and P(z)=z(a+b-z)/(ab).
The zero set is {0,a+b}; a+b=1+e/2>1. Also
P(z)-1=-(z-a)(z-b)/(ab).
Thus the two 1-points are distinct, simple and strictly in the disk.
P'(z)=(a+b-2z)/(ab), so P'(0)=1/a+1/b>1/e.
Choose e sufficiently small for any prescribed bound. Therefore the supremum is +infinity and there is no maximizer.

## Lean

Goldberg/Problem1b.lean imports only Mathlib (pinned by the existing root project).
The public theorem historical_1b_unbounded asserts existence for every real threshold in an explicit disk-admissible subclass with two distinct simple 1-points; this subclass suffices for the original multiplicity-counted class. The theorem no_finite_upper_bound states the negation of existence of any finite uniform upper bound. Stronger entire witnesses are also proved. The derivative nonzero conditions encode simplicity, not a mere root count.

Run:
    lake env lean Goldberg/Problem1b.lean

The dedicated workflow compiles this file and checks printed theorem dependencies. **Passed on 2026-12-16**, at revision 9c5c3da79d20bf890432f0e5a64b917e8540e75a39815b810ef06635bdf913c7: https://github.com/Fonterwastaken/goldberg-constant/actions/runs/49735626495 . The verified final formulation is CountedAdmissible: exact finite enumeration of all 1-points, actual Mathlib AnalyticAt.order at each one, positive multiplicity, and total multiplicity two, with the original zero and derivative conditions. The theorems counted_class_unbounded, counted_class_no_finite_upper_bound, and counted_class_no_maximizer all passed. In total the audit checks eight final theorems; each depends only on propext, Classical.choice and Quot.sound. No A₂ theorem is used.

## Further analytic results (paper proofs, not formalized in Lean)

Let a_n,b_n be the two 1-points, ordered by modulus, for a sequence in the full historical class. The following are equivalent: |f_n'(0)| tends to infinity; |a_n| tends to zero; f_n tends locally uniformly to infinity on the punctured disk. In each case |b_n| tends to 1.

Proof: take any subsequence, extract convergent 1-point locations in the closed disk, then use Montel on the disk minus the finitely many limiting locations and zero. The spherical limit is either holomorphic or identically infinity: a nonconstant meromorphic limit with a pole is excluded by Hurwitz applied to 1/f_n on that punctured domain (or the maximum principle on a small circle around the pole). A finite holomorphic limit extends to convergence on every smaller disk via uniform convergence on a concentric circle avoiding the finite exceptional set and the maximum principle. An infinite limit forces exactly one simple 1-point in every smaller concentric disk by a contraction argument, which avoids Rouché. Indeed for any 0<r<R<1 with the circle |z|=R avoiding the finite exceptional set, g_n=z/f_n extends holomorphically to zero and tends uniformly to 0 on |z|=R. The maximum principle gives convergence to zero on the closed R-disk; Cauchy's derivative estimate gives g_n'→0 uniformly on the closed r-disk. Eventually g_n is a strict contraction of the closed r-disk into its interior. Banach's theorem gives exactly one fixed point, which is exactly a 1-point of f_n (g_n(0)=1/f_n'(0)≠0). It is simple because (f_n−1)=(z−g_n)/g_n and |g_n'|<1. For each fixed r one can choose such an R>r. Thus one limiting 1-point is zero and the other belongs to the unit circle. The finite alternative is impossible if the derivatives diverge (Cauchy) or the first 1-point tends to zero (uniform convergence would force f(0)=0=1). Conversely, uniform divergence on a fixed circle implies z/f_n(z) tends uniformly to zero there; it extends holomorphically to zero with value 1/f_n'(0), so the maximum principle proves the derivative divergence. The subsequence criterion yields the full sequence claims.

For the restricted class with both 1-points in |z|≤r<1, the above compactness argument proves a finite derivative supremum and existence of a maximizer whenever the class is nonempty: extract a locally uniformly converging maximizing subsequence, whose derivative at zero remains nonzero, and use Rouché on circles enclosing the two 1-points to preserve multiplicities and exclude any extra roots. For r≥1/2 the polynomial z(1-z)/(r(1-r)) gives the lower bound 1/(r(1-r)).

These are paper arguments only; independent originality review is not claimed. A proposed sharp restricted-class asymptotic and rigidity proof is now supplied in PROBLEM_1B_SHARP.md. No external notification was sent.

## Extension results and limits

See [PROBLEM_1B_EXTENSIONS.md](PROBLEM_1B_EXTENSIONS.md) for a universal rescaling limit, a rational quartic lower bound and matching exponential growth scale log M(r)=Theta(1/(1-r)), including liminf (1-r)log M(r)≥2π. These are paper proofs, not covered by the green Lean certificate. The subsequent [sharp manuscript](PROBLEM_1B_SHARP.md) derives the exact leading coefficient π² and asymptotic rigidity, subject to specialist review. Exact finite-radius extremizer uniqueness remains unresolved. The [formalization ledger](PROBLEM_1B_FORMALIZATION.md) separates verified facts from pending analytic dependencies.

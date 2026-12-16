# R86 — constructive projective generation and actual deck winding

Status: classical derivation and Lean source candidates, not an accepted proof of A₂=μ. The original model and final theorem gate are unchanged.

## 1. Projective generation of Gamma(2)

Write X=[[a,b],[c,d]], det X=1, with odd a,d and even b,c. The elementary matrices U(k)=[[1,2k],[0,1]] and V(k)=[[1,0],[2k,1]] are A^k and B^(-k), respectively. For integers x,y with y≠0, put D=|y| and j=floor((x+D)/(2D)). The remainder e=(x+D)-2Dj is in [0,2D), so x-2Dj=e-D lies in [-D,D). Choose k=-j if y>0, k=j if y<0. Then |x+2ky|≤|y|.

If c≠0, the odd/even first-column parity implies |a|≠|c| and a≠0. Apply U(k) to reduce |a| if |a|>|c|, or V(k) to reduce |c| if |c|>|a|. The determinant and all congruences are preserved. In either case |a|+|c| strictly decreases. Termination has c=0, ad=1, so a=d=±1 and b is even. This terminal matrix is a signed upper generator power. Undoing the steps yields X=±wordMatrix(w) for a finite word in A,A^-1,B,B^-1.

This proves generation, not the trace bound on cyclically reduced word length. Adjacent inverse cancellation and deletion of inverse first/last letters preserve abelianization; the latter changes the matrix by conjugacy. The length bound still needs the published Bergweiler–Eremenko Theorem 3.1 or its complete formalization.

New source Goldberg/R86GammaGeneration.lean contains a general induction candidate over |a|+|c|. Independent exact Python regression research/check_r86_gamma.py ran locally:
PASS: 16322 determinant-one Gamma(2) matrices, max 99 strict reductions, entry bound 100.
Finite regression is not proof of unbounded termination or Lean acceptance.

## 2. Actual logarithm character, before classifying a word

Let lambda be modular lambda on H. Since lambda and lambda-1 are holomorphic and never zero there and H is convex, choose holomorphic logs L0,L1. For a deck automorphism gamma, exp(Li(gamma z)-Li(z))=1. The difference is holomorphic on connected H, hence constant in 2pi i Z. Denote the two corresponding integers by chi0(gamma),chi1(gamma). Composition telescopes, so these are homomorphisms; inversion negates them, conjugation inside the deck group preserves them, and -I acts trivially.

The actual configuration has a period-one half-plane lift G. The finite zero and one factorizations give logarithms of f(exp Z(w)) and f(exp Z(w))-1 on the source strip with increments 2pi i times the actual respective masses. Comparing these logs with L0(G(w)), L1(G(w)) proves chi0(gamma)=zeroMass, chi1(gamma)=oneMass for the actual deck matrix, without assuming any target axis.

New source research/upstream/R86DeckWinding.lean formalizes the global logs, constant-difference lemma, additive increments, and actual two-fibre increments as candidates. It does NOT yet compute the characters at A and B in Lean.

## 3. Classical computation of the two generator characters

A acts by tau -> tau+2. Put q=exp(pi i tau). The normalized theta series give lambda(tau)=16q S2(q)^4/S3(q)^4 with S2(0)=S3(0)=1. As Im tau tends to infinity, q tends to 0 uniformly in Re tau, and the ratio H(q)=S2(q)^4/S3(q)^4 tends to 1 uniformly. For a sufficiently high horizontal line, |H(q)-1|<1 and |lambda(tau)|<1. This follows directly by uniform convergence of the power series on a sufficiently small closed q disk.

On that line use the logarithm log 16 + pi i tau + Log H(q) of lambda. Principal Log H(q) is single-valued because H is in the open disk centered at 1 of radius 1, and is periodic under tau+2. The increment is exactly 2pi i. For lambda-1 use i pi+Log(1-lambda(tau)); its increment is zero, since 1-lambda is in the same right-half-plane disk. Each expression is holomorphic on the entire sufficiently high half-plane. Global logs differ from these by constants, so the deck character of A is (1,0).

Let S(tau)=-1/tau. Matrix multiplication gives B=S A S^-1, and the modular transformation law gives lambda(S tau)=1-lambda(tau). Thus L0(S tau) is a log of 1-lambda(tau), differing from L1(tau) by a constant modulo the fixed log of -1; L1(S tau) is a log of -lambda(tau), differing from L0(tau) by a constant. Evaluate the B increment at S tau and use the A computation to get (0,1). Consequently the character of any actual word is its signed abelianization (countA,countB).

This closes the classical generator-index argument from the actual modular functions, but is NOT a new kernel-verified statement. It uses standard theta and S-transform identities already represented in the project.

## 4. Parabolic exclusion without assuming a word classification

A nontrivial parabolic integral determinant-one matrix, up to sign, has trace 2 and a rational fixed cusp: the kernel of X-I has a primitive integer vector (a rational eigenvector). Extend the primitive vector to a unimodular integral basis using Bézout. In that basis the matrix is [[1,k],[0,1]]. Since Gamma(2) is normal and congruent to identity modulo 2, k is even. Thus the original projective deck map is SL(2,Z)-conjugate to A^j for a nonzero integer j. The identity case gives both indices zero.

The modular S and T identities imply that conjugation by an SL(2,Z) element transforms lambda by one of the six Möbius permutations of {0,1,infinity}. Along the high line used above, the lambda curve lies in a small punctured disk about 0 and winds j times there. Its image under one of the six transformations winds around the transformed puncture: (j,0), (0,j) or (-j,-j), with j signed. This follows from the local order +1 at a finite puncture, or simple pole at infinity; equivalently factor the rational cross-ratio into q times nonzero analytic factors and their reciprocals. None of these pairs has both entries positive and unequal. Thus actual configuration deck matrices cannot be parabolic or identity. Traces in Gamma(2) are 2 mod 4, so elliptic matrices with |trace|<2 are impossible.

This classical deduction removes a separate unproved peripheral-word assumption. The integral basis construction, the six-transform identity on actual logs and this deduction still require Lean formalization.

## 5. Remaining trace and classification bridge

For a hyperbolic real Möbius map, conjugate its fixed points to 0 and infinity by an orientation-preserving real Möbius map. Choose the order so the map is dilation by exp(L), L=2 acosh(|trace|/2)>0. The principal log of -i times the resulting upper-half-plane coordinate, divided by L, gives a holomorphic map of the source strip to |Im w|<pi/(2L), with period increment +1. The source width bound gives log(1/r)≤2pi²/L. Existing scalar cutoff and congruence arguments reduce the trace to at most 14 under r≤51/2000.

Use Bergweiler–Eremenko, Goldberg's constants, arXiv:1111.2296, Theorem 3.1: |trace w|≥2 length(w) for the nonparabolic alternating-block word. This is a published theorem, not a result newly proved here. Their Corollary 5.1 already classifies an actual minimizer into the five words (up to switching fibres). For a classical proof one can cite it directly, avoiding a redundant independent proof of global word classification. A strict Lean release must formalize the theorem or find a proved alternative.

## 6. Status of the other gates

D01 cutoff: actual conformal witness and harmonic-measure bridge not kernel verified.
D02/D03: projective generation and logarithm character sources added; generator values/parabolic exclusion and general hyperbolic width/trace classification still require integration.
D04/D05: original R84/R85 exact arithmetic rerun passes all 7 test groups. Actual Fourier projection/exclusions, including finite trace-14 boxes, remain open.
D06: R83 attainment still compiling.
D07/D08: actual surgery and stationary family still open in Lean.
F01: no unconditional Goldberg.goldberg_final; independent expert review and priority check have not occurred.

The six explicitly audited generation declarations and seven winding declarations are 13 NEW CANDIDATES only. The R86 module under Goldberg/ is explicitly compiled by the unified workflow, not imported into the verified active library until it passes. No verified count is increased.

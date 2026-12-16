# R49 — theta envelope and two-height recovery

Status: partial mathematical proof; Lean source pending CI. No full gate closed.

## 1. Pointwise analytic envelope, independent of the product formula

Let q=exp(pi i tau) and Q=|q|. For tau in the standard PSL(2,Z) fundamental domain, Im tau>=sqrt(3)/2, so 0<Q<1/14. For instance pi>3.14 and sqrt(3)>1.73 imply pi sqrt(3)/2>2.7161, and the partial exponential Taylor sum through degree 8 at 2.7161 exceeds 14 (the rational comparisons are reproduced by check_r49_envelope.py).

Define S2=1+sum_(n>=1) q^(n(n+1)), S3=1+2 sum_(n>=1) q^(n^2), S4=S3(-q). Absolute convergence and comparison with geometric series give

|S2-1| <= Q^2/(1-Q^2) <= 1/195,
|S3-1|, |S4-1| <= 2 Q/(1-Q) <= 2/13.

Indeed n(n+1)>=2n and n^2>=n for n>=1. Thus
194/195<=|S2|<=196/195,
11/13<=|S3|,|S4|<=15/13.

Use the standard theta identities lambda=16q S2^4/S3^4 and 1-lambda=S4^4/S3^4 (Jacobi quartic identity). Direct rational comparisons give
8Q<=|lambda|<=32Q, 1/4<=|1-lambda|<=4.

Write u=|lambda| and v=|1-lambda|. The six modular transforms of lambda have absolute values u,v,u/v,1/u,1/v,v/u. Each lies between Q/128 and 128/Q: u and v are in [Q/128,128], and u/v is in [2Q,128Q], hence also in [Q/128,128]. Reciprocation preserves the larger symmetric interval [Q/128,128/Q]. Therefore for each transform L,
|log |L|| <= log(128/Q)=pi Im tau+log 128.

For arbitrary tau=x+iy in H, let tau'=gamma tau belong to the standard fundamental domain. The elementary identity Im(gamma tau)=y/|c tau+d|^2 gives Im tau' <= max(y,1/y): for c=0, d=±1; otherwise |c tau+d|^2>=c^2 y^2>=y^2. The modular transformation law gives lambda(tau) as one of the six transforms of lambda(tau'). Consequently

|log |lambda(tau)|| <= pi max(y,1/y)+log 128.

This is the previously used envelope in the theta evaluator, now with each small-q and cross-ratio step spelled out. Classical modular transformation and fundamental-domain facts are standard; see NIST DLMF 20.7, 23.15 and 23.18. They have not yet been connected to the exact upstream lambda function in Lean. In particular R47 ThetaPairing still awaits CI, and the complementary identity and reduction to the fundamental domain must be linked, rather than supplied as new premises.

## 2. Two-height Fourier reconstruction

For the periodic analytic logarithm H, use symmetry to choose its nonconstant Laurent coefficients real. Let B_n(y) be the nth real-part Fourier coefficient. Exact height scaling and conjugation yield 2B_n(y)=A_n exp(-2 pi n y)+A_-n exp(2 pi n y). For Y>0 put E=exp(2 pi n Y)>1, p=B_n(Y), m=B_n(-Y). Then

A_n=2(E m-p/E)/(E^2-E^-2),
A_-n=2(E p-m/E)/(E^2-E^-2).

The new algebraic Lean lemma r49_two_height_solve recovers both modes without any interval assumptions. The actual integral identity requires conjugation/real-part interchange and periodic Laurent representation, not just height scaling. The sampling identity and alias bound must then be instantiated with the actual coefficients.

If |p|,|m|<=Benv, the formula implies |A_±n| <= 2 Benv/(E-E^-1) = 2 Benv exp(-2 pi n Y)/(1-exp(-4 pi n Y)), exactly the envelope used by the existing five-profile certificate. Its classical derivation is now explicit, but the complete analytic Fourier representation and all concrete sample intervals are not kernel-proved. No D04 or D05 gate is claimed closed.

## 3. CI and scope

R48 run 49758190968 and R47 main/upstream were queued at the start. In completed run 49755101070 the three geometric theta-tail statements, the four Fourier DFT statements, the three alias-tail statements and the five R43 critical-point statements had only standard axiom dependencies. The whole library build failed on R45ArraySoundness and R45WindingIntegral; fixes were already committed in R47, and have not yet been confirmed. Earlier standard-axiom results are confirmations, not new mathematical gates.

R49 adds seven public Lean theorem sources and an exact rational scalar checker. The checker verifies only scalar comparisons, not the original analytic sample enclosures. No model or release criterion changes. Core 0/8, analytic groups 0/8, unconditional Lean 0/1, publication 0/2.

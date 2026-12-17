# R99: one-sided quadratic competitors imply the actual stationary equations

Status: elementary classical implication proved below, Lean candidate in Goldberg/R99QuadraticMinimizer.lean, not yet kernel accepted. This is not an unconditional solution of A2 = mu.

Let c be an actual configuration attaining A2=r>0, with finite marked set S and active set T={p in S: |p|=r}. Suppose, for each a,b in C, that the analytic surgery constructs for every sufficiently small t>0 an admissible configuration whose marked set is contained in the images E_t(S), with

|E_t(p)-p-t V(p)| <= C t^2  (p in S),

where C is independent of t, and on T

Re(conj(p) V(p)) = Re(a P(p)+b Q(p)).

The maps E_t and the configurations need not depend continuously or differentiably on t. We only need the above bound for all sufficiently small positive t. This matches the output of the residual correction route R88/R91, once the actual preliminary coordinate and coefficient have been constructed.

For each inactive p, the triangle bound
|E_t(p)| <= |p|+t|V(p)|+Ct² < r
holds for sufficiently small t>0. For an active p with alpha_p=Re(conj(p)V(p))<0,
|p+tV(p)|² = r²+2t alpha_p+t²|V(p)|² < r²
for sufficiently small t. Thus |E_t(p)|² is at most
r²+2t alpha_p+t²|V(p)|²+2rCt²+C²t⁴.
The expression minus r² is t times a polynomial with strictly negative constant term 2 alpha_p. Consequently |E_t(p)|<r for all sufficiently small positive t. Finiteness of S provides one common small interval for all marks. If alpha_p<0 for every active p, then every mark of an admissible competitor lies strictly inside the radius r. Its enclosing radius is the finite maximum of the moduli of its marks, which is strictly smaller than r, a contradiction to attainment.

Therefore no choice a,b makes Re(aP+bQ) strictly negative on all of T. Apply the finite-dimensional separation theorem to the real linear subspace {(Re(aP(p)+bQ(p)))_{p in T}: a,b in C}. The nonnegative dual vector has sum 1. Testing against a=1,i and b=1,i yields the SAME weights lambda on T with
sum lambda_p P(p)=0, sum lambda_p Q(p)=0.

For the actual velocity field of R91, put
Q_p(d)=conj(p)/(p-d)-r² conj(p)²/(1-d conj(p)).
At each active point,
Re(conj(p)V(p)) = Re(a(1-r²)conj(p)-c Q_p(d)).
Since r<1, both coefficients of conj(p) and Q_p(d) range freely. The preceding implication therefore gives the actual stationary weights on the actual minimizer. It uses no independently postulated stationary data and no assumed differentiable family of corrected maps. The actual analytic existence of the quadratic-error competitors is still required; an elementary implication cannot supply it.

To reach the unconditional target, one still needs the actual compact surgery and residual correction as a family, normalized support and rotation leading to R53/R17, the actual G1 Fourier bound on the same configuration, global classification, actual G8 exclusion and the cutoff. The R99 Lean candidate replaces the no-descent/dual assumption by the one-sided quadratic family, not by a new assertion that A2=mu. No change to the original final statement, no extra axioms and no release claim.

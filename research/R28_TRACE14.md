# R28 — remove two modular certificates from the classical proof

This is an optional shortcut using a published slit modulus estimate. It is not a new unconditional Lean theorem. The round-annulus route remains available if one wishes to avoid formalizing Dubinin's symmetrization.

Suppose all marks lie in radius r <= r0=51/2000 and the monodromy is A^4 B or A^2 B A B A B. In either case the absolute trace is 14 and there are q distinct marks, 2<=q<=7. Bergweiler–Eremenko, Goldberg's constants (2013), proof of Theorem 1.3, gives the following lower bound on 2 pi mod of the disk slit along the radial segments containing the marks:
log(1/r)+(2/q) log(1+sqrt(1-r^(2q))).
Use the same cyclic target cover (or the upper bound in the cited proof) for the upper bound 2 pi²/L = pi²/acosh(7), with L=2 acosh(7). These estimates apply to the actual annulus and actual monodromy, not just an abstract profile.

For the lower bound use r<=r0, q>=2 and q<=7, hence
log(1/r)>=log(1/r0)>183/50,
r^(2q)<=r0^4<1-(99/100)^2,
log(1+sqrt(1-r^(2q)))>log(199/100)>17/25.
Therefore 2 pi mod > 1349/350.

On the other hand sqrt(48)>69/10 and exp(13/5)<139/10=7+69/10, so acosh(7)=log(7+sqrt(48))>13/5. With pi<22/7,
2 pi mod <= pi²/acosh(7)<2420/637.
But 1349/350 >2420/637. Contradiction.

All three exponential comparisons are established by the exact rational upper bound sum_{j=0}^{24} x^j/j! + x^25/(25!(1-x/26)), which follows from the positive Taylor series and geometric ratio bound. The standalone script check_trace14.py reproduces the scalar comparisons without any third-party library. It has been run locally with exact Fraction arithmetic; the new CI run must still be observed.

This provides a direct exact version of the trace-14 part of BE Corollary 5.2 using the independently derived cutoff mu<51/2000. It eliminates the need to use the (4,1) and (4,3) Fourier/Jensen computations when writing a short classical proof. It does not eliminate the (3,1), (3,2) and (2,1) arguments. The trade-off is an explicit reliance on the published slit modulus theorem, whose Lean formalization is not yet present. The alternative five-word round-only proof has fewer geometric dependencies and remains useful for a future full Lean formalization.

No claim of a solution or priority is made by this shortcut.

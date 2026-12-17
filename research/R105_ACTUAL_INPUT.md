# R105 — actual central-line composition and simpler sufficient G8 error

For the normalized actual source map F(x)=x+c+u(x)/(2 pi i) on the real
line, 2 pi |Im F(x)| <= 2 pi |Im c|+|u(x)|. This follows by taking
real parts of u(x)=2 pi i(F(x)-x-c) and using the triangle inequality.
Thus the actual target log reconstruction in R85 applies at F(x):
q exp(2 pi |Im F(x)|) <= q exp(2 pi E) exp(U) <= b < 1.
For G1 use (E,U,q,sigma,b)=(.15359,.76,.082,2.63,.47);
for G8 use (.05063,.26,.208,1.376,.38).
This requires the actual classified source lift and R96 normalization,
not an arbitrary independent composition height.

For G8 retain all |n|<=10 (including zero). Put v equal to the actual
six-mode-pair source truncation. For retained n, |n(u-v)|<=10*.000004014<1.
Use the standard Mathlib bound
|exp(nu)-exp(nv)| <= 2 |n| |u-v| exp(|n|U).
The ordinary Taylor bound at degree 10 is <=2(|n|U)^11/11!
since |n|U<=2.6<6. These weaker inequalities are sufficient; the
sharp integral difference estimate is unnecessary. The constant mode
can be included directly: n=0 makes both error contributions zero,
so its imaginary branch constant is irrelevant.

Exact Fraction arithmetic using current DFT65_32 signed endpoint arrays:
EA < .002247863, weighted retained mass < 9.605,
source tail < .000004014, Taylor error < .000000051.
Hence the full error is at most
.002247863+.000004014*(3+2*9.605)+.000000051 < .002338.
The coefficient-majorant tail term EA is also > .00224 by the
positive Taylor lower estimate. The R104 original residual budget is
at least EA, and the joint kernel norm upper factor is <1.5. Replacing
that original budget by .002338 increases the upper cap by at most
1.5*(.002338-.00224). The R104 maximum 3.487143186017
therefore becomes at most 3.487290186017 <3.487291<3.49.
No change to finite signed cancellation, coefficient boxes, or
polynomial tail. The new proof uses only standard exponential
inequalities and the actual HasSum truncation from R94.

R105ActualInput.lean contains candidate actual height and HasSum
bridges, and a pointwise uniform G8 approximation theorem.
R105InputScalars.lean contains candidate scalar inequalities.
These remain uncompiled. Local Fraction calculations with the
extracted current endpoints confirm the bounds; the repository
script is set to read the live source. Actual finite signed box
instantiation, global deck classification, cutoff, minimizer and
realized variation remain open. No unconditional solution.

# R24C — small four-box exact certificate for G1

This is an alternative to the larger R17 Fourier derivative certificate. It yields the weaker bound r0|H'/H|<4/5, which still contradicts the stationary bound >99/100. Exact local rational tests passed. The integer recurrence is now implemented directly in Lean; actual compilation is required. The analytic input enclosures and complete connection to the holomorphic functions are NOT yet kernel-verified.

Use the same notation as R17 §3. For each nonzero target mode with |n|<=16, take a_n to be the smaller of the exact interval magnitude and 1500*.082^|n|, rounded upward to 10^-18. For |n|>16 retain the exponential envelope. Put W_n=a_n sigma^|n| exp(|n|U), using certified upper exponential bounds. With b=.47, M=1500, the omitted-mode tail is <=2M b^17/(1-b), and its weighted-by-|n| version is <=2M b^17(17-16b)/(1-b)^2. The Lipschitz constant for the composition in the Wiener norm can be bounded by 2+sum_{1<=|n|<=16}|n|W_n plus the weighted tail. This is sharper than treating every mode by the coarse envelope.

Truncate to |n|<=4 for target modes, |n|<=3 for u, Taylor degrees k<=8, and positive output modes j<=6. Bound the total l1 truncation error by EA+EU+EK:
- EA=sum_{4<|n|<=16}W_n+2M b^17/(1-b);
- EU=U_tail times the preceding Lipschitz constant, where U_tail is the R17 geometric bound with NU=3;
- EK=sum_{1<=|n|<=4} a_n sigma^|n| (|n|U)^9/[9!(1-|n|U/10)].
The exact rational script verifies error <.473 and total l1 norm of the truncated expression <30. Thus the contribution from error and positive tail to the derivative is <R*.473+30*7 R^7<.077.

For each of four closed shift intervals the script rounds |u_n|, |A_n s^n| and jR^j upward at scale 10^9. The 49-index recurrence for u_tr^k/k! covers every possible coefficient since its support is [-3k,3k] and k<=8. It rounds every multiplication/division upward. The output is a bound for the positive derivative series including the .077 error. The exact integer outputs are 789012631, 567624175, 512904158, 624940943 at scale 10^9. All are <800000000. The script rechecks the input data and integer recurrence, and Goldberg/R24ShortCertificate.lean attempts the same recurrence using ordinary kernel reduction. The original stronger <.6 result remains available in R17. Neither the Python script nor a successful Lean reduction alone verifies the analytic modular coefficients or infinite-series majorization.

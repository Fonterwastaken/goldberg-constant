# R57A / R60A — short theta and finite projection certificates

Status: exact integer-interval and rational local replay; not Lean theorems about actual configurations. Both scripts use the existing cert_extra interval primitives and their explicit Taylor remainder bounds. Tested locally with a transcription of these primitives. Repository CI independently replays the committed code. The actual modular envelope, periodic lift, Fourier recovery and source deficit hypotheses still need integration.

## Common sample reduction

For each of G1 and G8 use N=32, two heights +/-1/20 and the exact reflection symmetry of the real part of log lambda on the fixed axis. Only x=i/32, i=0,...,16, are needed on each line. Thus 34 distinct modular samples replace 256. Keep signed modes -16,...,16. The exact alias bound is 2 M qa^(N-K)/(1-qa^N), K=16. At Nyquist n=16 the positive and negative omitted progressions may contain the opposite retained mode, but the stated bound still includes it (no distinctness of recovered DFT bins is assumed). The two-height inverse and the independent analytic exponential envelope both apply. In the G1 case M=1500, q0=.082, qa=.113; G8 M=640, q0=.208, qa=.29.

Use S2=1+sum q^(j(j+1)), S3=1+2 sum q^(j^2). At J=5 (G1), q<=.35; at J=6 (G8), q<=.56. Norm tails are respectively qs^((J+1)(J+2))/(1-qs^(2J+4)) and 2 qs^((J+1)^2)/(1-qs^(2J+3)); inflate both real and imaginary components by the norm error. The real log-lambda identity is the same as R50/R55. The sample scripts check every q bound, geometric alias constants, and source strip deficit/shift constants exactly. The global modular envelope used to justify the height bound is still a formal dependency.

## G1: four boxes, new scalar cap < .82

Truncate the shifted target modes at 4, u modes at 3, Taylor degree at 8, derivative projection at 6, as in R24C. Use the actual signed coefficient intervals from the smaller sample grid, rounded in magnitude at 10^-12 and intersected with the analytic envelope. The error E_A+E_U+E_K is bounded pointwise, with exactly the geometric and exponential Taylor estimates of R57-R60; it is <= .472913303. The constant term plays no role in derivative projection, so omit it when bounding the truncated polynomial. Weighted uniform error plus polynomial tail <= .107344620. The four exact upward-rounded integer outputs at scale 10^9 are 819357251, 597968795, 543248778, 655285563. All are <820000000, hence <.99 after rescaling. This is a new arithmetic alternative, not a proof of the analytic inputs in Lean. Keep the existing R24 kernel certificate as a regression reference; no change to the main active theorem statement.

## G8: eight shift boxes and smaller finite recurrence

Truncate target modes at 10, u modes at 6, Taylor degree at 10, positive projection at 8. Use the same signed cancellation K=g0-c g_-1, c=A1*s/3, from R14D. The constant part of K is A0-6*pi*t-A1*A_-1/3. At Taylor degree k set D(n,k)=n^k*A_n for nonzero retained n; D(0,1)=3; other D(0,k)=0. The coefficient of the cancellation is s^n (D(n,k)-A1*D(n-1,k)/3) times the (-n)-coefficient of u^k/k!, with the n=NA+1 term explicitly retained. Compute the signed difference before taking the interval magnitude. Positive coefficients are bounded by the ordinary finite convolution. The uniform error <= .002284911, and the nonconstant polynomial supremum <= 8.075773. The K error is (1+|c|)*err and the positive projection error is err*R/(1-R); the polynomial tail is poly*R^9/(1-R). Negative moments follow from the three actual zeros, with contribution <=3r/(1-r). Exact replay over 8 closed equal shift intervals gives maximum rounded upward 3.435062 <3.44<3.49. A test of 4 intervals failed (first bound 3.490915133371), so do not adopt it. The prior 64-box certificate remains a fallback.

## Reproduction and limitations

Run from the root:
python3 research/round/check_short_g1_theta.py
python3 research/round/check_short_g8_theta.py

The shorter scripts do not resolve R55's actual point-box certification, all real Fourier identities, or G1's realized extremal variation. All 8 core and 8 analytic gates remain open. No priority claim or independent review. The previous R54 green active build (219 dependency declarations across 58 modules) remains the technical baseline. R55I run 49774403824 was still checking scalar boxes when inspected; no successful new kernel check asserted.

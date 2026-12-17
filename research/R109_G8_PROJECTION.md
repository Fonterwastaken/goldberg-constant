# R109 — direct conditional G8 replay and projection soundness

R106 active CI 50130968817: full active library build succeeded and 269 declarations / 68 modules audited; release gate failed because Goldberg.goldberg_final is absent. R106 upstream 50130968753 failed in DiskReflectionCorrection at 70–71 (unexpanded conjugations and zero terms); R82ReflectedCoefficient failed downstream. R109 replaces the failing ring chain by explicit map/zero simplification and field_simp using z and conjugate nonzero. Candidate repair only, not a confirmed kernel pass.

R109G8Projection supplies four candidate Lean declarations: D signed enclosure, K signed enclosure retaining exact zero, positive degree nested ceiling, and sum of positive projections. R104 supplies the cancellation and convolution soundness; the new declarations have not passed the kernel. A complete actual polynomial, uniform bound, and finite rational Lean instantiation are still required.

Independently executed exact BigInt rational replay of the four G8 intervals using live DFT65_32 and R106 G8 source array, R105 uniform residual 2338/10^6 and conservative kernel norm 3/2. Recomputed all 2680 source convolution entries and every signed/positive projection, no old cap used. Caps at scale 10^12:
3487276322009, 2878829130689, 2347558234269, 1889049721509.
Base ceilings: 3212231913595, 2581691975134, 1974243200261, 1386339901526.
All below 3490000000000. Python reproducer included in strict CI; pending. This is a conditional arithmetic certificate, not actual analytic exclusion. No whole core, final theorem or publication gate has closed.

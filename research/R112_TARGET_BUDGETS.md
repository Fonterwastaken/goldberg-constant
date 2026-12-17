# R112 — actual paired target scalar budgets

Exact independent BigInt arithmetic on the live DFT65_32 tables produced 16 paired magnitude/weighted bounds and 16 paired Taylor bounds. To stay within the R107 proven argument range, use exp(n*0.26) <= upperExp(n*0.26/2)^2. Each pair is rounded upward at 10^12. Weighted sum (1..10) <= 9604238606271/10^12. Tail 11..16 <= 2099562792/10^12, remaining geometric tail <= 148299410/10^12. Taylor sum <= 50998/10^12. Combined residual <= 0.002337058028 < 0.002338 using the same source tail 4014/10^9. The Python regression is included in the fast and strict workflows.

R112TargetBudgets.lean adds seven candidate lemmas: table replay from actual DFT, exponential bound, actual paired coefficient bound, all-mode phase bound, finite scalar budgets, sum of all positive Taylor degrees, and geometric remainder. No new kernel acceptance is claimed. Remaining: apply the actual coefficient bounds to the weighted pair sums and to the subtype-indexed tail required by R105; identify the full Taylor expression with constant, mass term and degree sum; instantiate signed/positive integer certificate in Lean; and classify the actual geometry. No unconditional profile or release gate is closed.

R111 arithmetic CI is green; R108 strict is still running, R111 strict pending at inspection. R112 is cumulative on the same research branch.

# R40D — upstream Poisson audit

Observed run 49743590523: all eight imported analytic foundations, four annulus/strip bridge theorems, two actual Configuration lift theorems, and all three PoissonBridge statements printed only propext, Classical.choice and Quot.sound. In particular r32_poisson_at_one is now kernel checked. The workflow stopped at GlobalDeck.lean line 34, where Convex.contractibleSpace expects U.Nonempty rather than a point of the subtype. R40D supplies that witness. The global deck statement must still be recompiled; winding-to-word and trace identification remain mathematical obligations.

The Poisson statement applies to a normalized function already written as a finite Blaschke product times a holomorphic zero-free factor. Connecting this to arbitrary Configuration, including multiplicities and rescaling, and deriving the Fourier evaluation are not yet established by this pass. No unconditional solution is claimed.

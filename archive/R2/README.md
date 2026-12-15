# Goldberg R2

- PROOF.md: proof of a structural reduction for G1; not a proof of A2 = mu.
- verify.py: exact symbolic identities, complete residue check, finite descent sanity check. Requires Python and SymPy. Run `python verify.py`.
- Monodromy.lean: uncompiled Lean/Mathlib draft of the arithmetic kernel. Run in an existing Mathlib project with `lake env lean Monodromy.lean`. It does not formalize covering theory, Schwarz–Pick, or the full descent.

No GitHub publication or Lean compilation claimed. Numerical threshold is illustrative only; the theorem uses the exact expression. Literature novelty has not been established.

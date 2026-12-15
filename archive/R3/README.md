# Goldberg R3 — finite-core area estimate

Research draft; no independent review, no Lean compilation, no GitHub publication.

- PROOF.md: analytic proof and published inputs; global lower bound A2 >= 0.0095; explicit expression ~0.0095671149.
- verify.py: exact rational checks (Python 3 standard library only), run `python verify.py`.
- Arithmetic.lean: draft Lean/Mathlib arithmetic checks, not a proof of the geometric theorem.
- verification.txt: output of the actually executed Python certificate.

Open cases: G1 (two simple zeros, one simple 1-point) and G8 (three simple zeros, two simple 1-points), up to exchange. Novelty not established by exhaustive literature review.

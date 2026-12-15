# Goldberg A2 — R7 review package

**Draft for review, not a published or independently certified theorem.**

- `review_note.pdf` — four-page mathematical review note.
- `review_note.tex` — editable LaTeX source (pdflatex twice).
- `check_bounds.py` — fresh rational verifier, Python 3 standard library only.
- `verification.txt` — actual successful output.
- `AUDIT.md` — scope, review questions, limitations and release gate.
- `SHA256SUMS.txt` — SHA-256 integrity hashes (not a proof of correctness).

Run `python3 check_bounds.py`. The geometric proof is not verified by the script. The main proposed result is A2 >= 489/50000, not the exact value of A2. The project was developed with AI assistance; authorship is not assigned in this review draft.

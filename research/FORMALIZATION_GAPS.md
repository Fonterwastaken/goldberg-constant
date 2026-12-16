# Publication gate and remaining formalization

The manuscript R17 is a complete **candidate** analytic-computational argument. The full conjecture has NOT been kernel-verified, and mathematical correctness and priority are not independently established.

The exact target is the unconditionally quantified theorem `Goldberg.goldberg_final : Goldberg.A₂ = Goldberg.μ` in the actual model, not an implication from an assumed bound, a new axiom, or a differently defined constant. Run `bash research/lean_release_gate.sh` after implementing that theorem. Until it passes, do not announce a fully Lean-verified breakthrough.

Formalization dependencies still required:
- trace and slit modulus bounds, finite-core area lemma and their application to every Configuration;
- exact harmonic-measure bound on the actual two-point infimum, including its identification with the published covering constant;
- Montel compactness and critical-point existence for G1;
- normalized quasiconformal deformation, differentiability of the Beltrami solution, first variation and the stationary quadratic;
- modular lambda uniformization/product, strip Fourier bounds, Laurent projection, and a Lean soundness proof for the interval/Taylor/convolution certificates;
- Poisson–Jensen and the G8 exclusion on the actual configuration model.

R17Collision is the elementary complex-norm part of the proof and R17 uses its conclusion rather than assuming the 0.99 inequality. The new CI tests must be observed; no success is claimed before actual logs. The standard library Python scripts independently regenerate enclosures, not kernel proofs of their correctness.

External review: request specific criticism of R17 §§3,5,6,8 and G8. A public GitHub commit is not peer review and does not guarantee priority. No announcement, journal submission or email is authorized by this commit.

R19: the real stationary-root implication is now implemented in Goldberg/R19Stationary.lean (verify its CI); the analytic derivation and connection to the configuration remain required. The exact final gate is enforced at the end of research CI.

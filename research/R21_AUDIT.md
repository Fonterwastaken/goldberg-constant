# R21 — reuse of formalized analysis and proof dependency audit (2026-12-16)

The final equality is NOT yet kernel-verified. R19 and R20 compilation and dependency audit passed at run 49687107496. The workflow failed at the final theorem gate, with "unknown identifier Goldberg.goldberg_final". That is a genuine missing proof, not a CI syntax problem.

## Upstream foundations identified

Ziang Li and Yusheng Luo, *Formalization of Sullivan's No Wandering Domains Theorem in Lean*, arXiv:2609.16027 (September 2026), repository https://github.com/will1491/no-wandering-domains, revision 0a6497b0cc9ed39a6a705bf013449635894b56d0, Apache-2.0. Their source contains MRMT, analytic dependence of the principal solution, sphere Montel–Carathéodory, a modular lambda lift on balls, and Schwarz–Pick. The README claims standard axioms only; this project has not yet independently rebuilt these claims. The upstream uses Lean/Mathlib v4.33.0 rather than this repository's v4.19.0. Do not mix incompatible .olean files. The new isolated workflow builds the selected upstream modules at that pin and checks the axioms of eight specific theorems. It does not import unverified external claims into Goldberg or replace our publication gate.

Important distinction: mrmt_holomorphic_dependence_principal covers the scaled compactly supported coefficient t*mu and pointwise analytic dependence of a principal solution. R17 uses a nonlinear parameter-dependent coefficient, a circle-reflected normalized disk solution, its infinitesimal equation and marked-point velocities. These require additional work even if the upstream audit is successful. The modular lambda lift is for balls; an annular periodic lift, explicit deck transformations, q-product and exact coefficient estimates still require a bridge.

## Simplification of the G1 variation algebra

For three support points u_i of modulus one and real positive weights lambda_i with sum 1 and weighted barycenter zero, write x_i=conj(u_i), P(t)=prod(1-t*x_i). Then the numerator S of sum lambda_i/(1-t*x_i) is
S=1-t*sum(x_i),
because sum lambda_i*x_i=0 and the second coefficient is (prod x_i)*sum lambda_i*u_i=0.
Consequently G=2S/P-1 and B=(G-1)/(G+1)=(S-P)/S. Direct expansion gives
S-P=(prod x_i)*t^2*(t-sum u_i).
Thus B is the degree-three Blaschke expression without a general classification theorem. Since Re G>0 in the disk, S has no zero there. At a support point, S=lambda_i*prod_(j!=i)(1-u_i*x_j), which is nonzero by positive weights and distinctness. At other circle points Re G=0 and P!=0, so S!=0. Hence |sum u_i|<1. For two support points the barycenter forces equal weights and antipodality; the same algebra gives B(t)=eta*t². This provides a shorter path from the weighted radial annihilation to the normalized stationary equation. The analytic first variation and weight existence remain to be formalized. See R21Foundations for polynomial identities, not the whole analytic proof.

## Certified arithmetic infrastructure

R21Foundations also implements the two-line Fourier inversion and norm majorant, interval-product soundness for arbitrary signs, and finite convolution majorization. These are components of the certificate proof. The code does not yet formally verify the Python implementation, the integer rounding, the infinite series or the modular analytic representation.

## Status of all six requested gates

1. Variational theorem: analytic candidate and shorter algebra; upstream MRMT/normal-family audit pending. Still not fully formalized.
2. Modular uniformization: upstream ball-lift and metric results identified; annular lift/product/trace bridge missing.
3. Fourier–Jensen certificate soundness: exact arithmetic scripts pass; elementary formal soundness additions pending CI; end-to-end soundness missing.
4. Hyperbolic reduction: same mathematical proof as R17 §8; full surface covering/modulus and finite-core proof missing.
5. Final theorem: not present. The strict release gate must fail.
6. Independent review: drafts to the original authors exist; no external report or acceptance. Literature search did not establish scientific priority.

The candidate is not a verified breakthrough. All results introduced here must be checked against the actual CI logs. The external upstream audit is a test of dependency availability, not a new proof of Goldberg's conjecture.

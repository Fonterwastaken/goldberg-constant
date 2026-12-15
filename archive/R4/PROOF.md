# Goldberg A2 — R4: three distinct marked points

Status: partial mathematical results; not a proof of the conjecture. The exact numerical certificate has been run. The analytic proofs have not been independently reviewed or formalized in Lean. No novelty or priority claim is made.

## 1. Setting and sources
Let G1 consist of holomorphic functions f on D with one simple zero a and exactly two distinct simple 1-points b,c. Write r=rho(f)=max(|a|,|b|,|c|). Let mu be the value of the two-point extremal of Bergweiler–Eremenko (BE), Goldberg's constants, J. Anal. Math. 119 (2013), 365–402, https://arxiv.org/abs/1111.2296, Theorems 1.4–1.5. It is approximately 0.0252896. Their Theorem 1.2 gives an outer-geodesic length bound L=2 acosh(3) for G1; for total multiplicity at least 4 it gives rho>=exp(-pi^2/acosh(5))>0.013. The proof of their Theorem 1.3 gives the Dubinin radial-slit modulus estimate used below.

## 2. Cusp-tail refinement of R3
Let X be the disk punctured at q>=2 points, gamma its outer simple closed geodesic, ell its length in curvature -1 normalization, C the finite-area core, F the exterior funnel. Gauss–Bonnet: area(C)=A=2*pi*(q-1). The standard collar theorem gives pairwise disjoint cusp neighborhoods of horocycle length and area 2, disjoint from gamma (e.g. McMullen, *From dynamics on surfaces to rational points on curves*, cusp-collar theorem in https://legacy-www.math.harvard.edu/~ctm/papers/home/text/papers/real/real.pdf, Theorem 2.20; or Fanoni, thesis, Theorem 2.9, https://fanoni.perso.math.cnrs.fr/thesis.pdf). Alternatively apply the finite-area collar theorem to the double of C across its geodesic boundary. The cusp neighborhoods lie inside C, since a cusp tail is connected and disjoint from gamma.

For 0<y<1 set T=2*q*y, D=-log y. For every embedded annulus Aann in X with outer generating free homotopy class, we prove

    mod(Aann) <= M_y(ell,q)
    = (pi/2 + atan((A-T)/ell))/ell
      + 4*q/ell^2 * (atan(y)-y/(1+y^2)).                 (1)

Proof. Lift Aann injectively to S in the cyclic cover Y associated with gamma. The projection is a local isometry and injective on S. Parametrize Y by x mod 1 and signed distance u from the axis, metric du^2+ell^2 cosh^2(u) dx^2. The conformal coordinate t=atan(sinh u)/ell gives the flat metric dx^2+dt^2, so the flat to hyperbolic area ratio is 1/(ell^2 cosh^2(u)). A conformal parametrization of S by the flat unit-circumference cylinder of height mod(Aann), followed by Cauchy–Schwarz on every horizontal circle (its image winds once and hence has flat length >=1), proves mod(Aann)<=area_flat(S).

Choose the positive half of Y to be the lift of the outer funnel adjoining the axis. It maps bijectively and isometrically to F. If a point of S maps anywhere into F, its distance |u| to the axis is at least the distance of its image to gamma, because projection is a local isometry. The latter is exactly the funnel coordinate of the image. Injectivity on S then bounds the entire flat area over F by the flat area pi/(2 ell) of that half-cylinder, even if some points in the negative half project into F. All points over C are in the negative half.

Each cusp neighborhood is a cylinder with depth v>=0 and hyperbolic area element 2 e^(-v) dv after integrating its angular coordinate. Its part with v>=D has area 2y. Let H be the union of these deep parts. Then area(C\H)=A-T. The part S0 over C\H has hyperbolic area at most A-T. In the negative half-cylinder the hyperbolic density relative to flat area is ell^2 sec^2(ell*t), increasing with |t|. For a fixed flat area s, the adjacent strip -s<t<0 minimizes hyperbolic area: compare the set differences with the strip using equal flat area and monotonicity of the density. Thus ell*tan(ell*s)<=A-T and area_flat(S0)<=atan((A-T)/ell)/ell.

For every point in a cusp at depth v, any path to gamma must first leave its standard cusp, so its distance to gamma is at least v. Since |u| dominates this distance, the flat area over H is at most

    (2q/ell^2) integral_D^infty e^(-v) sech^2(v) dv
    = (4q/ell^2) (atan(y)-y/(1+y^2)).

The integral follows from t=e^(-v) and integration of 4t^2/(1+t^2)^2. Injectivity ensures each image point contributes at most once. Add the three bounds. QED.

For fixed q,y, M_y is decreasing in ell (all terms are positive and individually decreasing). Put B=exp(-2*pi*M_y(L,q)) for a length lower bound L. BE's radial-slit annulus estimate yields

    r >= B*(1+sqrt(1-r^(2q)))^(2/q).                     (2)

If 16 B^(2q)<=1 this implies the explicit bound B*(1+sqrt(1-16 B^(2q)))^(2/q): if r>=4^(1/q)B it is immediate, otherwise substitute r^(2q)<16 B^(2q) into (2).

G1: q=3, L=2 acosh(3), y=1/7. Numerical evaluation of the explicit expression gives 0.00978225386358836. verify.py proves r>977/100000 by exact rational arithmetic (assuming r<=0.026, otherwise trivial). If total multiplicity >=4, BE gives r>0.013; if there are exactly two marked points, BE Theorem 1.5 gives r>=mu. Hence A2>=977/100000. This argument does not depend on the R2 Hurwitz claim. For G8, q=5, L=2 acosh(5), y=1/11 gives approximately 0.0229449962 and the rational certificate r>229/10000. It does NOT exclude G8. The proof uses the published hyperbolic geometry and symmetrization theorems as inputs.

## 3. Collision-exclusion theorem for G1
Fix 0<r0<mu and choose r0<t<R<1 with t/R<mu. Set s=sqrt(r0). Let f be G1 with r<=r0, F=f-1. Let m=min_{|z|=t or |z|=R} min(|f(z)|,|F(z)|)>0, and H=max_{|z|<=r0}|F(z)/((z-b)(z-c))|, with removable singularities filled in. Then

    |b-c| >= 2 sqrt(m/H).                               (3)

Proof. If the opposite strict inequality held, then |F(z)|<=H |b-c|^2/4<m for the entire straight segment [b,c], since the closed disk of radius r0 is convex. Choose eta between this upper bound and m. The component U of {|F|<eta} within |z|<t containing the segment is relatively compact in that disk, since |F|>=m on |z|=t. Its boundary is contained in {|F|=eta}. F:U -> {|w|<eta} is a proper holomorphic map (preimages of compact sets are compact in U), onto by openness and closedness. It has at least two distinct preimages of 0. If it had no critical point it would be a covering of a simply connected disk and, as U is connected, one-to-one, contradiction. Thus there is d in U with F'(d)=0 and |F(d)|<eta<m. By Rouche on both circles |z|=t,R, the functions f-F(d) and F-F(d) retain respectively one and two zeros with multiplicity inside each circle. The latter has a zero of multiplicity >=2 at d, and hence precisely one double zero inside |z|<R. The former has one simple zero, distinct from d. Consequently g(z)=f(Rz)-F(d) is holomorphic on D with exactly one simple zero and one double 1-point, both at moduli <t/R<mu. This contradicts BE Theorem 1.5. QED.

## 4. Explicit uniform separation
The Hempel–Jenkins estimate (curvature -1) on Omega=C\{0,1} is

    lambda(w) >= 1/(|w| (K+|log|w||)),
    K=Gamma(1/4)^4/(4*pi^2).

See Kim–Ma–Ma, *Estimates of the hyperbolic metric on the twice punctured plane*, formula (1.3), https://doi.org/10.5186/aasfm.2015.4058. It applies also to 1-f by invariance of Omega under w->1-w.

On the circle |z|=s=sqrt(r0) the winding numbers of f about 0 and 1 are 1 and 2. This forces the loop to contain a point with |f|=1: if |f|<1 everywhere its index about 1 is zero, and if |f|>1 everywhere its two indices coincide (homotope the centers). Likewise it contains a point with |F|=1. These anchor points may differ. The hyperbolic length of half the middle circle of the annulus r0<|z|<1 is pi^2/log(1/r0). From any anchor move on the shorter circular arc and then radially to any point with |z|=u, r0<u<1. The hyperbolic length of that path in the annulus is bounded by

    D(u)=pi^2/log(1/r0)+abs(log(tan(pi*log(1/u)/(2*log(1/r0))))).

Schwarz–Pick and the Hempel–Jenkins estimate give |log |f(z)|| <= J(u)=K*(exp(D(u))-1) and the same for F. Indeed along a path from modulus 1 the target length is at least log(1+|log |w||/K), by integration of the radial lower bound. Thus exp(-J(u))<=|f(z)|,|F(z)|<=exp(J(u)). The maximum principle applied to the holomorphic nonvanishing quotient F/((z-b)(z-c)) on |z|<=s gives H<=exp(J(s))/(s-r0)^2. Therefore (3) implies the fully explicit necessary condition

    |b-c| >= 2(s-r0) exp(-(J(s)+max(J(t),J(R)))/2).       (4)

Cauchy's derivative estimate on |z|<=r0 gives |f'|<=exp(J(s))/(s-r0), so |a-b|,|a-c| >= (s-r0) exp(-J(s)). These estimates are mathematically positive but extremely weak. For illustration r0=.02, t=.0225, R=.9, t/R=.025<mu (using the published numerical value), (4) is of order 10^(-290), not a useful numerical search cutoff. The symbolic result is conditional only on t/R<mu, without rounded constants.

## 5. Compactness and the exact outstanding alternative
Let alpha=inf_G1 rho(f). The BE double-1-point extremal (replace h by 1-h) can be approximated in G1: first restrict and dilate to f(Rz) with mu<R<1, then perturb by a small generic constant. Rouche on |z|=1 and disjoint small circles around the two marked points preserves the counts, and avoiding the finitely many critical values on the closed disk makes the double 1-point split into two simple points. Let R approach 1 and perturbations approach 0. Therefore alpha<=mu.

If alpha<mu, choose a minimizing sequence with all marked points in a fixed disk of radius r0<mu. Montel on r0<|z|<1 gives a spherically locally uniform subsequence. A constant limit 0,1 or any other finite constant contradicts the nonzero winding number around at least one of 0,1 on a fixed circle; a constant infinity limit contradicts their distinct winding numbers. A nonconstant limit omits 0,1,infinity on that annulus by Hurwitz. Ordinary locally uniform convergence there extends to the disk by the maximum principle on circles. Rouche preserves the total multiplicities 1 and 2 and no extra marked points occur. The points cannot collide across labels by continuity; if the two same-label points collide then BE Theorem 1.5 gives rho>=mu, contradiction. Consequently the infimum below mu, if it exists, is attained in G1 by a genuine three-point extremal with positive separation. Formula (4) quantifies the separation on each fixed r0<mu. If no such separated extremal exists, alpha=mu. This is the remaining proof obligation, not a resolution.

An additional necessary condition: a minimizing G1 extremal cannot extend holomorphically across any boundary point of D. If it did, choose a nearby point of the boundary arc where the extension avoids 0,1, and enlarge D by a small overlapping disk with no new marked points. The union is simply connected. A Riemann map from the enlarged domain to D taking 0 to 0 restricts to a strict Schwarz contraction on D, decreasing rho while preserving the counts under conformal change of variables, contradiction. This does not exclude functions with a natural boundary.

## 6. Alternative computational formulation
A strict G1 counterexample exists iff one exists with a polynomial with Gaussian-rational coefficients. Forward implication: dilate a hypothetical strict counterexample to f(Rz) with R<1 and rho(f)/R<mu. Taylor approximation on the closed unit disk, followed by sufficiently small rational coefficient perturbations, preserves all three simple points and the absence of additional points by Rouche on |z|=1 and small disjoint circles contained in |z|<mu. Converse immediate. Exact algebraic root counts can certify any witness. No effective uniform degree bound is obtained; an unsuccessful finite enumeration cannot prove the conjecture.

The new bounds and reductions are partial. In particular neither the harmonic comparison for all separated triples nor the G8 exclusion is established. Lean arithmetic file is uncompiled and does not formalize the analytic inputs. The Belgian Chocolate preprint arXiv:2611.38786 addresses a restricted symmetric interpolation problem; its threshold theorem cannot be invoked for arbitrary G1 triples without a separate reduction.

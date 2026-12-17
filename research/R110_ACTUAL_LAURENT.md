# R110 — exact Laurent degree evaluation for G8

For s=[-6,6], T=[-10,10], V_k(j)=exactCoeff(s,U,k,j), D_k(n) the complex shifted coefficient from R108, the degree k polynomial is exactly
  sum_{j=-70}^{70} (sum_{n in T} D_k(n) V_k(j-n)) z^j
  = (sum_{n in T} D_k(n) z^n) v(z)^k/k!.
For k<=10 the support is contained in [-10-6k,10+6k], so no numerical truncation occurs. The n=0,k=1 mass contribution is included and exp(2*pi*i*n*c)=xi^n for arbitrary complex xi=exp(2*pi*i*c). From the existing actual source log identity with zeroMass=3, J=6*pi*i*c+3*u+g(F). These exact identities are the bridge from R105 to R109.

Six candidate Lean declarations, no new kernel pass claimed. The independent exact Gaussian rational regression exercises full complex phases, all ten Taylor degrees, extreme support endpoints and equality to the original truncated Taylor expression. The regression and strict audit are required by the workflow. Still necessary: full formal assembly of the finite degree sum and its Laurent/Cauchy projection, actual source/target analytic bounds and global profile identification. This revision is cumulative on the R108 research branch. No completed core gate or release.

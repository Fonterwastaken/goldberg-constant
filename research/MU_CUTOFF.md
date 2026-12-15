# Exact upper cutoff for the two-point constant

Status: mathematical derivation using the published conformal representation and the maximum principle; exact rational arithmetic certified by check_mu.py. The harmonic argument itself has not been formalized in Lean or independently reviewed. This is not a solution of G1 or G8, and no novelty is asserted for the cutoff.

## Analytic input and domain

Bergweiler–Eremenko, *Goldberg's constants*, equations (7.3), (7.5), (8.3), (8.4): on Q3, the unit disk with two internally tangent disks at ±1 of radius sqrt(2)-1 removed, let H be the sum of the harmonic measures of the two removed circles. The two-point extremal constant is mu = tan(pi*(1-H(0))/4).

Use u=(1-z)/(sqrt(2)*(1+z)), v=1/(2u). The domain is mapped to Re u, Re v both strictly between 0 and 1. The left removed circle corresponds to Re u=1, the right to Re v=1. The outer circle corresponds to Re u=Re v=0 except at ±1. The substitution z -> -z exchanges u and v.

## Explicit harmonic subsolution

Set lambda=915719/10^6, b=(7/4,2,5/2), c=(32008,-366488,-135403)/10^6.
For F_b(u)=1/(b-u)-1/(b+u), define the real harmonic function

W=Re[lambda*(u+v)+sum c_j*(F_bj(u)+F_bj(v))].

It is bounded, because the real parts of u and v lie between 0 and 1 and b>1. On the outer circle W=0. On Re u=1 write u=1+iy, t=y²>=0. Direct substitution yields

W=lambda*(1+1/(2*(1+t)))+sum c_j*B_bj(t),

B_b(t)=(b-1)/((b-1)^2+t)-(b+1)/((b+1)^2+t)
       + ((2b-1)/((2b-1)^2+4b²t)+(2b+1)/((2b+1)^2+4b²t))/b.

The same formula applies to the other circle by symmetry. The certificate constructs the numerator P(t) of 1-W over a product of positive affine factors, using exact fractions. It checks every Bernstein coefficient on [0,1] and every coefficient of P(1+x), x>=0, is positive. Consequently W<=1 on the inner boundary circles. By the maximum principle W<=H. The two exceptional tangencies do not affect the comparison: add epsilon*log(|z-1|*|z+1|/4) to W-H, apply the maximum principle with negative divergent limits at ±1, then let epsilon decrease to zero.

At z=0, u=v=1/sqrt(2), and
W(0)=sqrt(2)*(lambda+sum 2*c_j/(b_j²-1/2)) > 96757/100000.
The strict inequality follows using sqrt(2)>1414213562/10^9, checked by squaring.

Finally,
pi*(1-H(0))/4 < (22/7)*(1-96757/100000)/4
< 51/2000 - (51/2000)^3/3 <= arctan(51/2000).

The last inequality follows by integration of 1/(1+x²)>=1-x² on [0,51/2000]. Since the angle is nonnegative and below pi/2, monotonicity of tan yields mu < 51/2000 = 0.0255 < 0.026.

The cutoff no longer relies on decimal rounding of a numerical extremal value. All rational inequalities can be reproduced by running python3 research/check_mu.py. The published conformal formula and the harmonic comparison are analytic inputs, not Lean-checked here.

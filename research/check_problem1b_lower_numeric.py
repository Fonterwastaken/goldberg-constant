#!/usr/bin/env python3
"""High-precision sanity check, NOT a proof of global root exhaustion.

Requires mpmath. Uses theta series at small nomes and modular inversion
on the negative real ray to avoid loss of precision near q=-1.
"""
import mpmath as m

m.mp.dps = 55
v = m.mpf(".98")
eta = m.mpf(".01")
beta = (1-v)/2
eps = (1-v)/(2*m.log(1+v))

def B(q):
    if q < 0 and abs(q) > m.mpf(".5"):
        y = -m.log(-q)/m.pi
        p = m.exp(-m.pi/y)
        return (m.jtheta(3, 0, p)/m.jtheta(2, 0, p))**4
    return (m.jtheta(4, 0, q)/m.jtheta(3, 0, q))**4

def J(w):
    T = w + beta + eps*m.log(1+w)
    return B((1-T)/(1+T))

print("fixed-parameter target", m.nstr(m.pi**2*(1-eta)*v, 25))
print("r,scaled_log_derivative,outer_radius,residual")
for rr in [".9", ".95", ".98", ".99", ".999", ".9999"]:
    r = m.mpf(rr)
    s = (1-eta)*v*(1+r)/(1-r)
    Z = lambda w: (s-w)/(s+w)
    w = m.findroot(lambda w: Z(w)*J(w)-1, (v, v+m.mpf(".01")))
    b = abs(Z(w))
    residual = abs(Z(w)*J(w)-1)
    assert b <= r
    print(rr, m.nstr((1-r)*m.log(J(s)),18), m.nstr(b,18),
          m.nstr(residual,4), sep=",")

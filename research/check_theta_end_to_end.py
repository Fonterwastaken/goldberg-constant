"""End-to-end arithmetic replay on the HULL of product and theta boxes.
An overlap test alone does not establish that the alternative boxes feed
the same downstream bound. Preserve the original files after replay.
The analytic soundness of the boxes remains a separate proof obligation.
"""
from pathlib import Path
import sys
import json
import subprocess

HERE=Path(__file__).resolve().parent
# Import first: this installs the Mathlib-shaped elementary operations.
import check_theta_mathlib_replay
from check_theta_coefficients import certify, profiles, read_table

g8=Path(sys.argv[1]).resolve()
g1=HERE/'G1/modular_coefficients.json'
extra=HERE/'round/extra_coefficients.json'
paths=[g1,g8,extra]
oldbytes={p:p.read_bytes() for p in paths}

def hull(old,new):
    assert set(old)==set(new)
    result={}
    for j in old:
        l,h=old[j];a,b=new[j]
        assert max(l,a)<=min(h,b)
        result[str(j)]=[str(min(l,a)),str(max(h,b))]
    return result

def write(p,v):
    p.write_text(json.dumps(v,indent=2)+'\n')

def run(p):
    subprocess.run([sys.executable,str(p)],cwd=p.parent,check=True)

try:
    extras=json.loads(extra.read_text())
    for profile in profiles:
        key=profile[:2];theta=certify(profile)
        if key==(2,1):
            write(g1,hull(read_table(g1),theta))
        elif key==(3,2):
            write(g8,hull(read_table(g8),theta))
        else:
            name=f'{key[0]},{key[1]}'
            from fractions import Fraction as Q
            orig={int(j):tuple(map(Q,v)) for j,v in extras[name].items()}
            extras[name]=hull(orig,theta)
    write(extra,extras)
    run(g8.parent/'check_jensen.py')
    run(HERE/'G1/check_short_kernel.py')
    run(HERE/'round/check_extra.py')
    print('PASS: all downstream contradictions on hull of product and theta boxes',flush=True)
finally:
    for p,raw in oldbytes.items():
        p.write_bytes(raw)

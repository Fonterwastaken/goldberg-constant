"""Convert the original point files to an importable, checked module graph.

The original source remains the authority. R98's exact source splitter
checks coverage and all 340 original Boolean kernel checks. Here only
module boundaries and visibility of the shared helpers change. The
original public statements and proof bodies remain byte-for-byte intact.
No olean from a diagnostic job is trusted or imported.
"""
from pathlib import Path
import re
from r98_point_shards import split_source

def generate(path, profile):
    src=path.read_text()
    pre,blocks,mid,final,tail,expected=split_source(src)
    name=path.stem
    namespace=f"Goldberg.Numerics{profile}"
    assert f"namespace {namespace}" in pre
    assert len(expected)==34
    footer=f"\nend\nend {namespace}\n"
    prints=re.findall(r"^#print axioms (\S+)\s*$",tail,re.M)
    shared=[f"{namespace}.{n}" for n in ("q_cutoff","axis_coords","actual_point")]
    names=[f"{namespace}.actual_{side}_{i}" for side,i in expected]
    assert set(prints)==set(shared+names) and len(prints)==37
    # Export the common helpers so their exact original proof bodies
    # can be reused by the independently kernel-checked point modules.
    common=re.sub(r"^private (?=(?:def|theorem) )","",pre,flags=re.M)
    assert re.sub(r"^private (?=(?:def|theorem) )","",pre,flags=re.M)==common
    assert not re.search(r"^private ",common,re.M)
    common_name=name+"Common"
    path.with_name(common_name+".lean").write_text(
        common+mid+footer+"".join(f"#print axioms {n}\n" for n in shared))
    modules=[]
    for i in range(4):
        ids=[j for j in range(34) if j%4==i]
        module=name+"Part"+str(i)
        modules.append(module)
        prefix=(f"import {common_name}\n\nnamespace {namespace}\n"
                "noncomputable section\n"
                "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n"
                "open LeanCert.Core LeanCert.API.Bounds\n"
                "open NoWanderingDomains Complex\n\n")
        proofs="".join(blocks[j] for j in ids)
        actual="".join(final[j] for j in ids)
        out=prefix+proofs+actual+footer+"".join(f"#print axioms {names[j]}\n" for j in ids)
        assert out.count("by decide +kernel")==5*len(ids)
        assert all(blocks[j] in out and final[j] in out for j in ids)
        path.with_name(module+".lean").write_text(out)
    # Downstream imports retain the original module name. Print every
    # original public theorem again, so the aggregate audit confirms
    # all names and their dependency axioms in the same environment.
    aggregate="".join(f"import {m}\n" for m in modules)+"\n"+"".join(f"#print axioms {n}\n" for n in prints)
    path.write_text(aggregate)
    print(f"R101 {profile}: 34 unchanged actual point statements, 170 kernel checks; 4 importable shards")

if __name__=="__main__":
    for profile in ("21","32"):
        generate(Path(f"R65Actual{profile}.lean"),profile)

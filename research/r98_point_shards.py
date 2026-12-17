"""Build a diagnostic subset of the original R65 point certificates.

No proof, interval endpoint, numerical precision or axiom is modified.
All 34 points are covered exactly once by the four shards. This is
diagnostic only: the unchanged integrated release gate is still required.
"""
import argparse
import pathlib
import re

def split_source(src):
    marks=list(re.finditer(r"^private def shifts_([01])_(\d+)\b",src,re.M))
    actual=list(re.finditer(r"^theorem actual_([01])_(\d+)\b",src,re.M))
    expected=[(str(side),str(i)) for side in range(2) for i in range(17)]
    assert [m.groups() for m in marks]==expected
    assert [m.groups() for m in actual]==expected
    bridge=src.index("open NoWanderingDomains Complex",marks[-1].end())
    end=src.index("\nend\nend Goldberg.Numerics",actual[-1].end())
    pre=src[:marks[0].start()]
    blocks=[src[m.start():n] for m,n in zip(marks,[x.start() for x in marks[1:]]+[bridge])]
    mid=src[bridge:actual[0].start()]
    final=[src[m.start():n] for m,n in zip(actual,[x.start() for x in actual[1:]]+[end])]
    tail=src[end:]
    assert pre+"".join(blocks)+mid+"".join(final)+tail==src
    for (side,i),b,f in zip(expected,blocks,final):
        assert len(re.findall(r"^private theorem point_",b,re.M))==1
        assert f"private theorem point_{side}_{i} :" in b
        assert f"actual_point _ _ _ _ point_{side}_{i}" in f
        assert b.count("by decide +kernel")==5
    return pre,blocks,mid,final,tail,expected

def shard(src,profile,index):
    pre,blocks,mid,final,tail,expected=split_source(src)
    ids=[j for j in range(34) if j%4==index]
    names=[f"actual_{expected[j][0]}_{expected[j][1]}" for j in ids]
    lines=tail.splitlines(keepends=True)
    suffix="".join(line for line in lines if not re.match(r"^#print axioms .*\.actual_\d+_\d+\b",line)
                   or line.split(".")[-1].strip() in names)
    out=pre+"".join(blocks[j] for j in ids)+mid+"".join(final[j] for j in ids)+suffix
    assert len(re.findall(r"^theorem actual_[01]_\d+\b",out,re.M))==len(ids)
    assert len(re.findall(r"^#print axioms ",out,re.M))==len(ids)+3
    return out,names

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("source",type=pathlib.Path)
    p.add_argument("profile",choices=["21","32"])
    p.add_argument("index",type=int,choices=range(4))
    p.add_argument("output",type=pathlib.Path)
    p.add_argument("manifest",type=pathlib.Path)
    a=p.parse_args()
    src=a.source.read_text()
    assert f"namespace Goldberg.Numerics{a.profile}" in src
    assert sum(len(shard(src,a.profile,i)[1]) for i in range(4))==34
    out,names=shard(src,a.profile,a.index)
    a.output.write_text(out)
    a.manifest.write_text("\n".join(f"Goldberg.Numerics{a.profile}.{n}" for n in names)+"\n")
    print(f"Diagnostic shard {a.profile}/{a.index}: {len(names)} unchanged actual point statements")

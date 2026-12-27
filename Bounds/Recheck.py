"""Resolve every deferred case by checking the complete infinite spiral."""
from collections import Counter
import json
from pathlib import Path
if not __debug__:
    raise SystemExit("Enable assertions.")
here=Path(__file__).resolve().parent
data=here if (here/'boards.json').exists() else here.parent/'discovery'
cat=json.loads((data/'boards.json').read_text())
import sys
sys.path.insert(0,str(data))
from Spirals import verify,words
words.update(json.loads((here/'extra.json').read_text()))
seeds=[]
for i,line in enumerate((here/'seeds.txt').read_text().splitlines()):
    n,*A=map(int,line.split())
    ordered=list(zip(A[::2],A[1::2]))
    S=set(ordered)
    assert n==len(S)
    if i<15:
        assert S==set(map(tuple,cat[f'B{i}'][0]))
    seeds.append(S)
    # Check each supplied ordering using the ant on the source set.
    p=(0,0)
    h=0
    b=S.copy()
    marks=S.copy()
    observed=[]
    for _ in range(12000):
        if p in marks:
            marks.remove(p)
            observed.append(p)
            if not marks:
                break
        h=(h+1+2*(p in b))%4
        b^={p}
        dx,dy=((0,1),(1,0),(0,-1),(-1,0))[h]
        p=p[0]+dx,p[1]+dy
    assert observed==ordered
plans=json.loads((here/'plans.json').read_text())
cases=[]
for line in (here/'Motif.txt').read_text().splitlines():
    if line.startswith('open'):
        n,*A=map(int,line.split()[1:])
        S=set(zip(A[::2],A[1::2]))
        assert len(S)==n
        cases.append(S)
assert len(cases)==len(plans)==22
for i,(S,(t,plan)) in enumerate(zip(cases,plans)):
    result=verify([S,t,plan])
    assert result['rays']
    print(i,json.dumps(result,separators=(',',':')),flush=True)

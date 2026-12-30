"""Finite independent check. Requires a C++17 compiler, Python 3.9+, no imports of the classifier."""
from collections import Counter, defaultdict
from pathlib import Path
from itertools import combinations
import tempfile
import subprocess
import csv
import os

if not __debug__:
    raise SystemExit("Keep assertions enabled.")
root=Path(__file__).resolve().parent
def read(path):
    with open(path) as f:
        return list(csv.DictReader(f))

with tempfile.TemporaryDirectory() as tmp:
    tmp=Path(tmp)
    exe=tmp/'audit'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O2',
                    str(root/'One-Black-Reunions'/'audit.cpp'),'-o',str(exe)],check=True)
    subprocess.run([str(exe),'40'],cwd=tmp,check=True,stderr=subprocess.PIPE)
    tours=read(tmp/'one.csv')[1:]
    words={(int(x['u']),int(x['v'])):x['W'] for x in read(tmp/'words.csv')}

assert len(tours)==2256
start=max(int(r['A']) for r in tours)
poses=defaultdict(list)
seeds=[]
paths=[]
classes={}
reps=[]
representatives=set()
links=defaultdict(set)
bits=defaultdict(int)
for idx,r in enumerate(tours):
    x,y,A,X,Y,u,v,G,p,B=map(int,(r[k] for k in ['x','y','A','X','Y','u','v','G','p','B']))
    paths.append((u,v,p,B))
    seeds.append((x,y))
    word=words[u,v]
    # Work from the onset position and rotated cycle. The number
    # assigned to a trajectory is the first seed yielding that full block.
    q,j=divmod(start-A,104)
    px,py=X+q*u,Y+q*v
    tour=[]
    for i in range(j+104):
        h=word[(A-G+i)%104]
        if i>=j:
            tour.append((px,py,h))
        nxt=word[(A-G+i+1)%104]
        px+=(nxt=='E')-(nxt=='W')
        py+=(nxt=='N')-(nxt=='S')
    key=(u,v,tuple(tour))
    rep=classes.setdefault(key,idx)
    if idx==rep:
        reps.append(idx)
    for i,loc in enumerate(tour):
        row=poses[u,v,i,loc]
        for old in row:
            if paths[old]!=paths[idx]:
                links[old].add(idx)
                links[idx].add(old)
            if rep==idx and old in representatives:
                bits[old,idx]|=1<<i
        row.append(idx)
    if idx==rep:
        representatives.add(idx)

# In every simple graph sum over all combinations of three neighbors at
# a vertex only when enumerating fours. Start with common-neighbor triples.
triangles={tuple(sorted((a,b,c))) for a in links for b in links[a] for c in links[a]&links[b]}
quads={tuple(sorted((*g,c))) for g in triangles for c in set.intersection(*(links[x] for x in g))}
assert len(triangles)==55 and len(quads)==1
assert all(not set.intersection(*(links[x] for x in q)) for q in quads)
quad=next(iter(quads))
assert sorted(seeds[x] for x in quad)==[(4,8),(9,-7),(16,-2),(17,-11)]
residues={g:set() for g in triangles|quads}
for (_,_,i,_),row in poses.items():
    if len(row)<3 or len({paths[x] for x in row})<3:
        continue
    for g in combinations(row,3):
        if g in residues:
            residues[g].add((i+start)%104)
    if set(quad)<=set(row):
        residues[quad].add((i+start)%104)
assert not residues[quad]
by_seed={tuple(sorted(seeds[x] for x in g)):residues[g] for g in triangles}
stored={tuple(sorted((int(r['x'+c]),int(r['y'+c])) for c in 'ABC')):set(map(int,r['residues'].split()))
        for r in read(root/'triples.csv')}
assert by_seed==stored
print('C++17 found 2,256 records. At a common late block starting at',start,
      'the 55 triples, all their joint residues and the quartet agree.')

# Use the Bron-Kerbosch maximal clique recurrence, followed by deduplication
# of subsets. This is a separate algorithm from the ordered prefix search.
neighbors=defaultdict(set)
for a,b in bits:
    neighbors[a].add(b)
    neighbors[b].add(a)

def maximal(r,p,x):
    if not p and not x:
        yield tuple(sorted(r))
    elif p:
        u=max(p|x,key=lambda a:len(p&neighbors[a]))
        for v in p-neighbors[u]:
            yield from maximal(r+[v],p&neighbors[v],x&neighbors[v])
            p.remove(v)
            x.add(v)

supports=set()
maxcount=0
for group in maximal([],set(reps),set()):
    if len(group)>=3:
        maxcount+=1
    for k in range(3,len(group)+1):
        supports.update(combinations(group,k))
assert len(supports)==327453
states=Counter()
for g in supports:
    b=(1<<104)-1
    for v in g[1:]:
        b&=bits[g[0],v]
    states[len(g),len({paths[x] for x in g}),bin(b).count('1')]+=1
assert states=={(int(r['distinct_tails']),int(r['distinct_paths']),int(r['F'])):int(r['groups'])
                for r in read(root/'tails.csv')}
print('The maximal-clique enumeration found',maxcount,'maximal groups of at least three distinct tails.')
print('All 327,453 supports and their aggregated frequencies agree. This finite audit uses no infinite extrapolation.')

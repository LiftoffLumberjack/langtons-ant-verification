"""Optional finite audit. Discover the terminal records afresh in C++17.
Compare all touched pairs up to 40 blank highway periods by direct pose grouping.
No inputs from the main computation are used to discover the C++ records.
"""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import csv
import os
import subprocess
import tempfile
from classify import ROOT, DATA, locate, signature, WORDS, RAYS, RATE

def read(path):
    with open(path) as file:
        return list(csv.DictReader(file))

with tempfile.TemporaryDirectory() as tmp:
    tmp=Path(tmp)
    prog=tmp/'audit'
    subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O2',str(ROOT/'audit.cpp'),
                    '-o',str(prog)],check=True)
    subprocess.run([str(prog),'40'],cwd=tmp,check=True,stderr=subprocess.PIPE)
    found=read(tmp/'one.csv')
    words={(int(v['u']),int(v['v'])):v['W'] for v in read(tmp/'words.csv')}
assert words==WORDS
assert len(found)==2257
records={}
members=defaultdict(list)
for line in found:
    x,y,t,A,X,Y=map(int,(line[k] for k in ['x','y','contact','A','X','Y']))
    k=(name,n)=locate(x,y) if t>=0 else ('U',0)
    row=DATA[name]
    assert signature(*k)==tuple(int(line[a]) for a in ('u','v','p','B','G'))
    assert row['H']==line['H'] and int(row['contact'])+104*n==t
    for a in ('A','X','Y'):
        assert int(row[a])+n*int(row['d'+a])==int(line[a])
    if t<0:
        continue
    assert k not in records
    records[k]=line
    members[name].append(k)
assert len(records)==2256 and all(len(members[r])==20 for r in RAYS)
print('All 2,256 newly found terminal records plus the blank trajectory agree.')

# Reconstruct the original (unrotated) heading cycles from the incoming
# heading, displacement and clock. Start every trace at a single late time.
time=max(int(line['A']) for line in found)
seen=defaultdict(list)
observed=Counter()
for k,line in records.items():
    X,Y,A,u,v,G=(int(line[f]) for f in ['X','Y','A','u','v','G'])
    w=words[u,v]
    q,i=divmod(time-A,104)
    x,y=X+q*u,Y+q*v
    assert w[(A-G)%104]==line['H']
    for step in range(i+104):
        h=w[(A-G+step)%104]
        if step>=i:
            at=(u,v,step-i,x,y,h)
            for other in seen[at]:
                observed[tuple(sorted((k,other)))]+=1
            seen[at].append(k)
        g=w[(A-G+step+1)%104]
        x+=(g=='E')-(g=='W')
        y+=(g=='N')-(g=='S')

# Independently expand the classification rules over this finite domain.
listed={}
for r in read(ROOT/'positive.csv'):
    left,right=r['left'],r['right']
    i,j=int(r['i']),int(r['j'])
    if r['kind']=='point':
        pairs=[((left,i),(right,j))]
    elif r['kind']=='product':
        if left==right:
            pairs=combinations(members[left],2)
        else:
            pairs=((a,b) for a in members[left] for b in members[right])
    else:
        assert r['kind']=='diagonal'
        pairs=(((left,i+k),(right,j+k)) for k in range(20))
    for a,b in pairs:
        if a not in records or b not in records:
            continue
        key=tuple(sorted((a,b)))
        assert a!=b and key not in listed
        listed[key]=int(r['F'])
        same=all(records[a][c]==records[b][c] for c in ('u','v','p','B'))
        assert same==bool(int(r['same_path']))
        assert r['lag']==(str(int(records[a]['G'])-int(records[b]['G'])) if same else '')
assert observed==listed
print('Direct equal-pose comparison agrees for',len(records)*(len(records)-1)//2,
      'unordered pairs, including',len(observed),'positive pairs.')
print('Finite C++ and Python cross-check passed.')

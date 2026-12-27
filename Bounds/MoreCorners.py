"""Check all locally admissible corner passages of the specified vocabulary."""
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable Python assertions.")
here=Path(__file__).resolve().parent
data=here if (here/'words.json').exists() else here.parent/'discovery'
words=json.loads((data/'words.json').read_text())
words.update(json.loads((here/'extra.json').read_text()))
arms = ('32','44','108')
D = ((0,1),(1,0),(0,-1),(-1,0))

def draw(word, h=0):
    x = y = 0
    reads = []
    for b in word:
        assert b in 'RL'
        reads.append((x,y,b))
        h = (h+(1 if b=='R' else -1)) % 4
        x,y = x+D[h][0],y+D[h][1]
    return x,y,h,reads

for k,step in zip(arms,(4,6,10)):
    x,y,h,reads = draw(words[k])
    assert (x,y,h)==(0,step,0)
    assert min(u-v+y for u,v,b in reads)==-1
    x,y,h,reads = draw(words[k],3)
    assert (x,y,h)==(-step,0,3)
    assert max(u-v for u,v,b in reads)==2
for k,w in words.items():
    if '+' in k:
        a,n,b = k.split('+')
        assert w==words[a]+words['32']*int(n)+words[b]
    else:
        assert len(w)==int(k)
corners = [k for k in words if draw(words[k])[2]==3]
assert len(corners)==20

@lru_cache(None)
def fragments(dist,limit):
    if dist>=limit:
        return [()]
    return [(a,)+t for a in arms
            for t in fragments(dist+draw(words[a])[1],limit)]

def signature(k,incoming,outgoing):
    word = ''.join(words[a] for a in incoming[::-1]+(k,)+outgoing)
    dx,dy,h,reads = draw(word)
    visited = [0]*6
    final = [0]*6
    first = [0]*6
    for x,y,b in reads:
        y -= dy
        d = x-y
        if abs(d)>17:
            continue
        M = max(x,y)
        assert -7<=M<=3
        j,r = divmod(3-M,2)
        bit = 1<<(2*(d+17)+r)
        if visited[j]&bit:
            if bool(final[j]&bit)!=(b=='L'):
                return None
        elif b=='L':
            first[j] |= bit
            final[j] |= bit
        final[j] ^= bit
        visited[j] |= bit
    if first[0]:
        return None
    return tuple(zip(visited,first,final))

labels = {}
count = 0
for k in corners:
    dx,dy,h,reads = draw(words[k])
    for p in fragments(dy,19):
        for q in fragments(-dx,20):
            count += 1
            s = signature(k,p,q)
            assert s is not None
            assert labels.setdefault(s,k)==k
keys = list(labels.values())
table = list(labels)
print('corners',len(corners),'passages',count,'signatures',len(table))

def legal(seq):
    black = 0
    for j,i in enumerate(seq):
        visited,first,final = table[i][j]
        if (black & visited)!=first:
            return False
        black = (black & ~visited) | final
    return True

all_ids = range(len(table))
G = {(i,):{(j,) for j in all_ids if legal((i,j))} for i in all_ids}
for length in range(2,7):
    while True:
        live = {u for u in G if G[u]} & {v for u in G for v in G[u]}
        if len(live)==len(G):
            break
        G = {u:G[u]&live for u in live}
    print('length',length,'vertices',len(G),'edges',sum(map(len,G.values())))
    if length<6:
        G = {u+v[-1:]:{v+w[-1:] for w in G[v] if legal(u+v[-1:]+w[-1:])}
             for u in G for v in G[u]}

omissions = {}
totals = Counter()
for u in G:
    for v in G[u]:
        assert u[1:]==v[:-1]
        seq = u+v[-1:]
        assert all(legal(seq[j:]) for j in range(6))
        names = [keys[i] for i in seq]
        assert names==names[:2]*3 and names[0]!=names[1]
        pair = tuple(sorted(names[:2]))
        totals[pair] += 1
        seen = 0
        for j,i in enumerate(seq):
            seen |= table[i][j][0]
        holes = [(b//2-17,b%2) for b in range(70) if not seen & (1<<b)]
        assert omissions.setdefault(pair,holes)==holes
for pair in sorted(totals):
    print(pair,'edges',totals[pair],'missing (d,r)',omissions[pair])
assert len(totals)==10 and [p for p in totals if not omissions[p]]==[('181','69')]

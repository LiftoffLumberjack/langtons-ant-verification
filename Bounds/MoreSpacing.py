"""Force the spacing using only the central eleven diagonals."""
from MoreCorners import table

def restrict(s):
    # Offset j in the original double layer contributes at offsets
    # 2*j and 2*j+1 in the new single layer calculation.
    mask = sum(1<<(2*(d+17)) for d in range(-5,6))
    return tuple(tuple((x>>r)&mask for x in triple)
                 for triple in s for r in (0,1))

empty = ((0,0,0),)*12
signatures = {restrict(s) for s in table}
assert empty not in signatures
options = [empty]+sorted(signatures)
print('Spacing signatures including gap',len(options))

def permitted(seq):
    black = 0
    for j,key in enumerate(seq):
        visited,first,final = options[key][j]
        if (black & visited)!=first:
            return False
        black = (black & ~visited) | final
    return True

ids = range(len(options))
G = {(i,):{(j,) for j in ids if permitted((i,j))} for i in ids}
for n in range(2,6):
    while True:
        live = {u for u in G if G[u]} & {v for u in G for v in G[u]}
        if len(live)==len(G):
            break
        G = {u:G[u]&live for u in live}
    print('Spacing length',n,'vertices',len(G),'edges',sum(map(len,G.values())))
    if n<5:
        G = {u+v[-1:]:{v+w[-1:] for w in G[v] if permitted(u+v[-1:]+w[-1:])}
             for u in G for v in G[u]}
patterns = {tuple(int(i!=0) for i in (u+v[-1:])[-3:]) for u in G for v in G[u]}
print('Spacing final triples',sorted(patterns))
assert patterns=={(0,0,0),(1,0,0),(1,0,1),(0,1,0)}

"""Verify every record against the ant, including every infinite extension."""
import csv
from pathlib import Path
from ray_certificate import walk, highway, verify, D, T, N
ROOT = Path(__file__).resolve().parent


def normalize(z, word, t0):
    assert len(word)==N and set(word)==set('NESW')
    rotations=[word[j:]+word[:j] for j in range(N)]
    assert len(set(rotations))==N
    first=min(rotations)
    i=rotations.index(first)
    x,y=z
    for h in word[1:i+1]:
        x += (h=='E')-(h=='W')
        y += (h=='N')-(h=='S')
    return x,y,t0+i,first


def check():
    prefix, tails=verify()
    print('Verified the 22 extensions, including the reverse block on R72.',flush=True)
    blank=walk(None,T+N)
    first={}
    for t,(x,y,h) in enumerate(blank[:T]):
        first.setdefault((x,y),t)
    assert set(first)==prefix and len(first)==1816
    with open(ROOT/'seeds.csv') as src:
        data=list(csv.DictReader(src))
    assert len(data)==1+len(first)+len(tails)==1839
    expected=[('U',None,-1,None)]
    expected += [('P'+str(i),s,t,None) for i,(s,t) in enumerate(first.items())]
    expected += [('R'+str(z[2]-T),z[:2],z[2],z) for z in tails]
    words={}
    for row,(name,seed,t,ray) in zip(data,expected):
        assert row['id']==name and int(row['contact'])==t
        assert (row['x'],row['y'])==(tuple(map(str,seed)) if seed else ('',''))
        A=int(row['A'])
        if ray:
            _,_,_,a,x,y,u,v,w,dt,dx,dy=ray
            assert A==a
        else:
            if not seed:
                assert A==9977
                path=blank
            else:
                assert 0<=A<=106258
                path=walk(seed,A+N)
            u,v=highway(path,A,seed)
            x,y,_=path[A]
            w=''.join('NESW'[h] for _,_,h in path[A:A+N])
            dt=dx=dy=0
        assert (int(row['X']),int(row['Y']),row['H'])==(x,y,w[0])
        X,Y,g,word=normalize((x,y),w,A)
        assert words.setdefault((u,v),word)==word
        p=X%2
        q=(X-p)//u
        assert dx%u==0
        values=(u,v,p,Y-v*q,g-104*q,dt,dx,dy,dy-v*(dx//u),dt-104*(dx//u))
        assert tuple(int(row[f]) for f in ('u','v','p','B','G','dA','dX','dY','dB','dG'))==values
    with open(ROOT/'words.csv') as f:
        rows=list(csv.DictReader(f))
        assert len(words)==len(rows)==4
        assert words=={(int(r['u']),int(r['v'])):r['W'] for r in rows}
    print('Verified 1,816 individual records, 22 progressions, the blank trace and all four words.')


if __name__=='__main__':
    check()

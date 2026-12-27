"""Check the article tables and short certificates, given the reviewed visit charts.
Run verify.py to reconstruct those charts and replay the full exclusion.
"""
from pathlib import Path
from collections import Counter
import sys
if not __debug__:raise RuntimeError('Enable assertions')
base=Path(__file__).resolve().parent
def read(rel):
    return (base/rel).read_text().splitlines()
names=('9f','9g')
def seed(name):
    assert name in names
    return {(-11,-3),(-8,-2),(-2,-2),(-1,1),(-1,3),(5,-8),(6,0),(9,2),(-2,-4 if name=='9f' else -6)}
rays={(2,-2):[(4,-11)],(-2,2):[(4,8),(6,7),(1,6)],
      (-2,-2):[(-13,-4),(-12,-2),(-6,-3),(-7,-3),(-4,-6)]}
exceptions={'9f':{(1,5),(9,-3)},'9g':{(1,5),(9,-3),(-2,-4),(-3,-6)}}
def gaps(name,limit):
    holes=set(exceptions[name])
    for (u,v),starts in rays.items():
        for x,y in starts:
            while max(abs(x),abs(y))<=limit:
                assert (x,y) not in holes
                holes.add((x,y))
                x+=u;y+=v
    return holes
def checkgap(name):
    # Prove equality of the two *infinite* sets by splitting step-two
    # progressions into pairs and aligning the origins in the outward part.
    rows=read('chart/proof/inputs/'+name+'.dat')
    n,a,b=rows[0].split()
    v=list(map(int,rows[1].split()))
    assert n==name and len(v)==18 and set(zip(v[::2],v[1::2]))==seed(name)
    single=set(exceptions[name]);tails=set()
    for (u,v),starts in rays.items():
        for x,y in starts:
            for bit in (0,1):
                i,j=x+bit*u,y+bit*v
                while min(abs(i),abs(j))<40:
                    assert (i,j) not in single
                    single.add((i,j));i+=2*u;j+=2*v
                assert i*u>0 and j*v>0
                tails.add((i,j,2*u,2*v))
    data=[tuple(map(int,s.split())) for s in rows[2:]]
    assert len(data)==int(a)+int(b) and len(tails)==int(b)==18
    assert len(single)==int(a)==(179 if name=='9f' else 181)
    assert single==set(data[:int(a)]) and tails==set(data[int(a):])
    assert max(max(abs(r[0]),abs(r[1])) for r in data)==55
    assert max(abs(abs(r[0])-abs(r[1])) for r in data)==13
    assert [max(abs(x),abs(y)) for points in rays.values() for x,y in points]==[11,8,7,6,13,12,6,7,6]
    assert (len(gaps(name,14)),len(gaps(name,15)))==((34,38) if name=='9f' else (36,40))
    print(name,'singletons and rays',len(single),len(tails))
    for h in (25,29):
        active={p for p in single if min(map(abs,p))<=h}
        assert len(active)=={('9f',25):116,('9g',25):118,('9f',29):134,('9g',29):136}[name,h]
        r=max(max(map(abs,p)) for p in active)
        if h==29:assert r==41
        print(' retained coordinate',h,'gaps',len(active),'max radius',r)
MOVES=((0,1),(1,0),(0,-1),(-1,0))
def steps(s,k):
    black=set(s)
    x=y=d=0
    for t in range(k):
        b=(x,y) in black
        yield (x,y,d,b,len(black))
        black.symmetric_difference_update([(x,y)])
        d=(d+(3 if b else 1))%4
        dx,dy=MOVES[d]
        x+=dx;y+=dy
def prefix(n):
    a=list(steps(seed(n),2128))
    assert min(v[4] for v in a[:93])==9 and min(v[4] for v in a[28:93])==18
    assert a[28]==(-2,-2,2,True,19) and a[92]==(-2,0,2,True,31)
    earlier={v[:2] for v in a[:92]}
    assert len(earlier)==40
    new={}
    for t,v in enumerate(a[92:],92):
        if v[:2] in earlier:new.setdefault(v[:2],t)
    assert earlier-new.keys()=={(-2,-1)} and max(new.values())==(2127 if n=='9f' else 2119)
    assert new[(-6,1)]==max(new.values())
    assert max(max(map(abs,v[:2])) for v in a[:400])==8
    assert a[27]==(-2,-1,a[27][2],False,18)
    print(n,'prefix',len(earlier),len(new),'last witness',max(new.values()))
def short(n):
    D=4014 if n=='9f' else 4006
    a=list(steps(seed(n),D+1))
    b=list(steps(seed(n)-{(-11,-3)},D+1))
    assert all(u[:4]==v[:4] for u,v in zip(a[:D],b[:D]))
    assert a[D][:2]==b[D][:2]==(-11,-3) and a[D][3] and not b[D][3]
    known={}
    for x,y,d,col,_ in a[92:]:known.setdefault((x,y),col)
    assert len(known)==(881 if n=='9f' else 879) and sum(known.values())==30
    count=0;mn=30;leaves=[]
    def visit(x,y,d,k,t,word):
        nonlocal count,mn
        # Track a full dictionary of forced colors and recount every step.
        while True:
            count+=1
            m=sum(k.values());mn=min(mn,m)
            assert count<=1500 and m>8
            if m+t>300:
                leaves.append(word)
                return
            u,v=MOVES[d];x-=u;y-=v
            if (x,y) not in k:
                for color in (0,1):
                    r=k.copy();r[x,y]=1-color
                    visit(x,y,(d+1-2*color)%4,r,t+1,word+str(color))
                return
            now=k[x,y];k[x,y]=1-now
            d=(d+1-2*now)%4;t+=1
    visit(*a[92][:3],known,0,'')
    expected='0 1' if n=='9f' else '00 010 0110 0111 1000 1001 101 110 11100 111010 111011 1111'
    assert mn==9 and count==(451 if n=='9f' else 1350) and leaves==expected.split()
    print(n,'D',D,'states',count,'minimum',mn,'leaves',*leaves)
def results():
    bands=read('strip/proof/receipt.txt')
    totals=Counter();wide=[0,0,0]
    for line in bands:
        r=line.split()
        if r[0]!='id':continue
        totals[int(r[3])]+=1
        k=r.index('wide')
        for i in range(3):wide[i]+=int(r[k+1+i])
        assert r[-1]=='0'
    assert totals=={4:10,5:11} and wide==[344,313,139]
    assert bands[-1].startswith('bands 21 searches 2429 directed trials 12770431 ')
    print('Band counts',dict(totals),wide)
    counts=[]
    for n,j in [('9f',0),('9f',28),('9g',0),('9g',28)]:
        log=read(f'fresh/{n}-{j}.log')
        assert log[1].startswith('poses 6050 ') and log[-1].startswith('PASS ')
        assert list(map(int,log[1].split()[2:]))=={('9f',0):[400,138,0],('9f',28):[414,55,0],
            ('9g',0):[462,197,0],('9g',28):[531,193,2]}[n,j]
        jobs=log[2:-1]
        probes=[list(map(int,x.split('|')[-1].split())) for x in jobs]
        r=(len(jobs),sum(p[0]>0 for p in probes),sum(p[0] for p in probes),max(p[-1] for p in probes))
        counts.append(r)
        print(n,j,log[1],*r)
    assert counts==[(150,46,537185019,14256),(172,19,269020257,12772),(150,49,793386525,12965),(229,19,329446232,13584)]
    assert sum(r[2] for r in counts)==1929038033
if __name__=='__main__':
    for n in names:checkgap(n);prefix(n);short(n)
    results()
    print('PASS tables and finite certificates')

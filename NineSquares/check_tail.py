"""Verify the exact common tail of Langton's ant walks 9f and 9g.
Usage: python3 check_tail.py PATH_TO_chart/proof/inputs
Reads just the seed coordinates. No external libraries or prior proof code.
"""
from itertools import product
from pathlib import Path
import sys

if not __debug__ or len(sys.argv)!=2:
    raise SystemExit('Use python3 check_tail.py INPUT_DIRECTORY with assertions enabled')

# Gaussian integer coordinates. All components computed here lie within +/-200001.
M,G = 20,28
Q = ((0,0),(1,0),(0,1),(2,0),(1,1),(0,2))
SWAP = {-3-4j,-3-6j}
NORTHEAST = {1+5j,1+6j,2+10j,2+11j,4+8j,4+9j,6+7j}

def split(z):
    x,y = int(z.real),int(z.imag)
    a,b = abs(x),abs(y)
    m,g = min(a,b),abs(a-b)
    sx,sy = (4 if x>=0 else -4),(4j if y>=0 else -4j)
    u = sx+sy if m>=M else 0
    v = (sx if a>b else sy) if g>=G else 0
    i,j = max(0,(m-M)//4),max(0,(g-G)//4)
    return z-i*u-j*v,i,j,u,v

# Bases have m <= M+3 and g <= G+3. Each active parameter grows in steps of 4.
R=M+G+6
classes={}
for x,y in product(range(-R,R+1),repeat=2):
    z=x+1j*y
    p,i,j,u,v=split(z)
    if p==z: classes[p]=(u,v)
assert len(classes)==5921

# Coefficients in 1,X,Y,binom(X,2),XY,binom(Y,2).
def fit(samples):
    a,b,c,d,e,f=samples
    return a,b-a,c-a,d-2*b+a,e-b-c+a,f-2*c+a

def shift(P,i,j,s,t):
    # Substitute X=i+s*A and Y=j+t*B, with s,t in {0,1}.
    a,b,c,d,e,f=P
    z=a+b*i+c*j+d*i*(i-1)//2+e*i*j+f*j*(j-1)//2
    return z,s*(b+d*i+e*j),t*(c+e*i+f*j),s*d,s*t*e,t*f

def make(name,cut):
    dat=(Path(sys.argv[1])/(name+'.dat')).read_text().splitlines()
    numbers=list(map(int,dat[1].split()))
    seed={x+1j*y for x,y in zip(numbers[::2],numbers[1::2])}
    assert dat[0].split()[0]==name and len(numbers)==18
    assert seed=={-11-3j,-8-2j,-2-(4j if name=='9f' else 6j),-2-2j,
                  -1+1j,-1+3j,5-8j,6,9+2j}

    board=seed.copy()
    z,h=0,1j
    trace={}
    for n in range(200000):
        if n==cut-1:
            assert z==-3-4j and ((z in board)==(name=='9f'))
        if n==cut:
            assert (z,h)==(-3-5j,-1j) and len(board)==143
            at_cut=board.copy()
        trace.setdefault(z,[]).append((n,h))
        h *= 1j if z in board else -1j
        board.symmetric_difference_update([z])
        z+=h

    # Build a finite proposal. Its validity is established by the two link tests.
    graph={}
    start=[]
    ne=set()
    for p,(u,v) in classes.items():
        six=[trace.get(p+i*u+j*v,[]) for i,j in Q]
        assert len({len(row) for row in six})==1
        graph[p]=[]
        if not six[0] and p.real>0 and p.imag>0:
            assert u==v==0
            ne.add(p)
        last=(-1,0,0,0,0,0)
        for k,column in enumerate(zip(*six)):
            times,heads=zip(*column)
            P=fit(times)
            assert len(set(heads))==1 and P[0]>last[0]
            assert all(c>=d for c,d in zip(P[1:],last[1:]))
            if P[0]==0:
                assert u==v==0
                start.append((p,heads[0]))
            incoming=heads[0]
            black=(p in seed) ^ bool(k%2)
            outgoing=incoming*(1j if black else -1j)
            graph[p].append((P,incoming,outgoing))
            last=P
    assert start==[(0,1j)] and ne==NORTHEAST

    # Split each free index into zero and 1+N. The destination increment
    # vectors certify the same destination class for the whole subcase.
    links=0
    for p,(u,v) in classes.items():
        for s,t in product(range(1+bool(u)),range(1+bool(v))):
            base=p+s*u+t*v
            for P,h,out in graph[p]:
                T=shift(P,s,t,s,t)
                for delta,heading in ((1,out),(-1,h)):
                    if delta<0 and T[0]==0: continue
                    r,i,j,w,b=split(base+delta*heading)
                    assert s*w==s*u and t*b==t*v
                    target=(T[0]+delta,)+T[1:]
                    assert any((a if delta==1 else e)==heading
                               and shift(V,i,j,s,t)==target for V,a,e in graph[r])
                    links+=1

    # No early event belongs to a varying class. Removing the early events
    # and subtracting the cut from all remaining time polynomials is exact.
    tail={}
    for p,L in graph.items():
        tail[p]=[]
        for P,h,out in L:
            if P[0]<cut:
                assert classes[p]==(0,0)
            else:
                tail[p].append(((P[0]-cut,)+P[1:],h,out))
    assert all(not tail[z] for z in SWAP)
    visits=[[P[0] for P,_,_ in graph[z]] for z in (-3-4j,-3-6j)]
    assert visits==([[1013,1017,1021,1029],[1025]] if name=='9f' else [[1013,1017,1021],[]])
    # Complete visit lists for the exceptional sites in Sections 4 and 12.
    for z,expected in [(-2-1j,[27]),(-2+0j,[12,16,20,92])]:
        assert classes[z]==(0,0) and [P[0] for P,_,_ in graph[z]]==expected
    total=sum(map(len,graph.values()))
    assert total-sum(map(len,tail.values()))==cut
    print(name,'cut',cut,'events',total,'links',links,'exceptional visits',visits)
    return at_cut,tail

f,F=make('9f',1030)
g,H=make('9g',1022)
assert f^g==SWAP and f-g=={-3-6j}
assert F==H
print('PASS common tail across',len(F),'classes and',sum(map(len,F.values())),'event polynomials')
print('PASS first common cut 1030/1022 at (-3,-5) south, preceding turns L/R')
print('PASS positive quadrant filled except for',len(NORTHEAST),'fixed sites on each board')

#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Finite certificate for complete coverage and a switch to ballistic motion.
Python 3.9+, standard library. Run without -O. See proof in the accompanying paper.
The 15-cell start is by Not a chance and a friend, transcribed from
https://nasqret.github.io/langton/ (entry for 15). No remote input is needed.
All fixed turn words below are extracted from direct simulation of that start.
"""
from collections import Counter, defaultdict
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
SEED = frozenset([(1, 3), (1, 1), (2, 0), (3, -1), (4, -1), (2, -2), (4, -2), (5, -2), (-1, -3), (2, -3), (3, -3), (1, -4), (2, -4), (1, -6), (0, -8)])
STEP = ((0,1),(1,0),(0,-1),(-1,0))  # N, E, S, W
V = 'RRRRLLLLRLRRRRLRLLLLRRRRLRLLLLRL'
FIX = {
    44: 'RRRRLLLLRLRRRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRL',
    69: 'RRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRL',
    108: 'RRRRLLLLRLRRRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLRRRRLRLLLLRRRRLRLLLLRL',
    181: 'RRRRLLLLRLRRRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRL',
}
# (initial copies, additional copies per double lap, fixed word length)
PLAN = ((2,2,181),(2,2,181),(1,1,44),(1,1,69),(0,1,108),(0,1,181),
        (4,2,69),(4,2,69),(1,1,108),(0,1,181),(1,1,44),(2,1,69))

def move(x,y,h,bit):
    h = (h + (1 if bit == 0 else -1)) % 4
    dx,dy = STEP[h]
    return x+dx,y+dy,h

def simulate(black, pose, length):
    black = set(black)
    path = []
    for _ in range(length):
        x,y,h = pose
        bit = int((x,y) in black)
        path.append((x,y,h,bit))
        black.symmetric_difference_update({(x,y)})
        pose = move(x,y,h,bit)
    return path, black, pose

def draw(pose, word):
    path = []
    for ch in word:
        assert ch in 'RL'
        bit = int(ch == 'L')
        path.append((*pose,bit))
        pose = move(*pose,bit)
    return path,pose

def double(n):
    return ''.join(V*(a+b*n) + FIX[k] for a,b,k in PLAN)

def symbols():
    # X=floor(x/4), Y=floor(y/4). At fixed residues a site has a
    # candidate visit indexed by n = sign*Z + c, where Z is X or Y.
    # Each row is an affine family of occurrences, stored in grid units.
    dic = defaultdict(list)
    x,y,h = 11,-7,0
    dx,dy = 4,-4
    assert len(V)==32 and all(len(w)==k for k,w in FIX.items())
    assert len(double(0))==1880 and len(double(1))==2392
    for block,(a,b,k) in enumerate(PLAN):
        path,(x1,y1,h1) = draw((x,y,h),V)
        ex,ey = x1-x,y1-y
        assert h1==h and abs(ex)+abs(ey)==4
        for part in (0,1):
            if part:
                x,y,h = x+a*ex,y+a*ey,h
                dx,dy = dx+b*ex,dy+b*ey
                path,(x,y,h) = draw((x,y,h),FIX[k])
                ex,ey = 0,0
            for m,(u,v,g,r) in enumerate(path):
                # Rewrite coordinates as normal and tangential.
                swap = bool(ex or (part and dx==0))
                p,q,f,j,w = (v,u,dy,dx,ex) if swap else (u,v,dx,dy,ey)
                assert abs(f)==4 and j in (-4,0,4)
                assert abs(p//4)<=5 and abs(q//4)<=5
                if not part:
                    assert abs(w)==4 and abs(j//w+b)<=1
                vec = (swap,p//4,q//4,f//4,j//4,w//4,a,b,block,part,m,g,r)
                dic[u%4,v%4].append(vec)
    assert (x,y,h,dx,dy)==(15,-11,0,4,-4)
    assert sum(map(len,dic.values()))==1688
    # Forward extent in the trigger frame. Complete earlier double laps
    # have the extra 4 units of clearance afforded by their index.
    for name,x0,y0,h,i,A,B in DIRECTIONS:
        xref=rotate(x0,y0,2-h)[0]
        for (rx,ry),rows in dic.items():
            for swap,p,q,f,j,w,a,b,block,part,m,g,r in rows:
                edge=xref+(8 if block<=i else 12)
                def forward(n,c):
                    u,v=p+f*n,q+j*n+w*c
                    u,v=(v,u) if swap else (u,v)
                    return rotate(4*u+rx,4*v+ry,2-h)[0]
                for k,l in [(0,0)] if part else [(0,0),(a-1,b)]:
                    assert forward(0,k)<=edge
                    assert forward(1,k+l)-forward(0,k)<=4
    return dic

def visits(x,y):
    X,Y=x//4,y//4
    result=[]
    for swap,p,q,f,j,w,a,b,block,part,m,g,r in TABLE[x%4,y%4]:
        normal,tangent = (Y,X) if swap else (X,Y)
        n = (normal-p)*f
        if n<0: continue
        d=tangent-q-j*n
        if part:
            if d: continue
            copy=0
        else:
            copy=d*w
            if not (0<=copy<a+b*n): continue
        result.append(((n,block,part,copy,m),g,r))
    return sorted(result)

def check_plane():
    assert all(max(abs(x//4),abs(y//4))<=5 for x,y in SEED)
    assert all(max(abs(x//4),abs(y//4))<=5 for x,y in PREFIX)
    hist=Counter()
    # n, copy, a+b*n-copy, tangent equality, n-n' use constants
    # <=15 in magnitude and forms X,Y, X+Y, X-Y, 2X or 2Y up to sign.
    # Clip the smaller absolute coordinate and their gap separately to
    # 17, preserving all signs. Thus |X| and |Y| need only reach 34.
    for X,Y in product(range(-34,35),repeat=2):
        for rx,ry in product(range(4),repeat=2):
            z=4*X+rx,4*Y+ry
            L=visits(*z)
            assert len({key for key,_,_ in L})==len(L)
            bits=PREFIX.get(z,[])+[r for key,g,r in L]
            assert all(bit==((z in SEED)^(i%2)) for i,bit in enumerate(bits)), z
            assert 1<=len(bits)<=12+(z==(0,0)), (z,bits)
            hist[len(bits)]+=1
    assert len(PREFIX[0,0])+len(visits(0,0))==13
    assert set(hist)==set(range(1,14))
    print('Coverage verified on',sum(hist.values()),'representatives. Min 1. Max 13 only at origin.')
    print('Finite histogram (representatives, not a density):',dict(sorted(hist.items())))

# Direction, initial mark coordinates, incoming heading, block, linear
# and constant coefficients of first contact. All indices start at zero.
DIRECTIONS = (('SE',13,-7,2,0,1624,2130),('SW',-5,-16,3,4,1816,2797),
              ('NE',8,13,1,7,1944,3283),('NW',-14,6,0,8,2008,3480))
def rotate(x,y,k):
    for _ in range((k-1)%4): x,y=y,-x
    return x,y

def check_switch():
    # Generate the short witness from x=4 and then compare locally.
    prefix,black,pose=simulate(SEED,(0,0,0),1595)
    assert pose==(4,9,1) and all((x,y)!=(4,9) for x,y,_,_ in prefix)
    assert max(x for x,y in black)<=12
    black.add((4,9))
    path,end,after = simulate(black,pose,174+104*4)
    W=[(x-4,y-9,h,c) for x,y,h,c in path]
    assert W[174][:3]==(5,-5,1) and W[173][3]!=W[277][3]
    first=W[174:278]
    word=''.join('RL'[r] for x,y,h,r in first)
    assert all(word!=word[k:]+word[:k] for k in range(1,104))
    assert (min(x for x,y,h,r in first),max(x for x,y,h,r in first))==(4,9)
    assert max(x for x,y,h,r in W[:174])<=8
    for k in range(4):
        assert W[174+104*k:278+104*k]==[(x+2*k,y+2*k,h,r) for x,y,h,r in first]
    assert after==(4+5+8,9-5+8,1)
    assert max(max(abs(x),abs(y)) for x,y,h,r in W)<=16
    for name,x0,y0,h,i,A,B in DIRECTIONS:
        sx,sy=rotate(1,1,h)
        assert 1880-256+sum(32*b for a,b,k in PLAN[:i])==A
        assert 2118+sum(32*a+k for a,b,k in PLAN[:i])+12==B
        assert max(rotate(x-x0,y-y0,2-h)[0] for x,y in set(PREFIX)|SEED)<=8
        # All tests on translated points are signs of affine functions
        # of n with integer coefficients and |constant| <=40.
        for n in range(42):
            mark=x0+4*n*sx,y0+4*n*sy
            key=(n,i,int(i==4 and n==0),0,12)
            assert mark not in PREFIX and visits(*mark)[0]==(key,h,0)
            touched=set()
            for x,y,g,r in W:
                if (x,y) in touched: continue
                touched.add((x,y))
                u,v=rotate(x,y,h)
                z=mark[0]+u,mark[1]+v
                assert max(abs(z[0]//4-sx*n),abs(z[1]//4-sy*n))<=8
                parity=len(PREFIX.get(z,[]))+sum(k<key for k,_,_ in visits(*z))
                assert r==((z in SEED)^(parity%2)^(z==mark)), (n,z)
        print(name,'verified. First read at 256 n^2 +',A,'n +',B)
    # If a second mark lies on a different ray, at least one coordinate
    # points the other way. Its separation there exceeds our inward reach.
    xmin=min(x for x,y,g,r in W)
    ymin=min(y for x,y,g,r in W)
    inward=max(-xmin,-ymin)
    for a in DIRECTIONS:
        for b in DIRECTIONS:
            if a!=b:
                assert any(u*v<0 and abs(u-v)>inward for u,v in zip(a[1:3],b[1:3]))
    # From repeat 3 its leftmost x is >=10 in the trigger frame. Only
    # the preceding two copies can affect a read. Their traces are fixed.
    print('Four rays verified. Extra NE case (4,9) checked. Offset 174. Period 104.')
    print('Highway word:',word)


def check_past():
    # Reversal at the midpoint of the edge just entering the origin.
    early,field,pose=simulate(SEED,(0,-1,2),4160)
    assert pose==(-8,-5,0) and len(field)==361
    assert min(x for x,y in field)>=-13
    assert min(x for x,y,h,c in early)>=-13
    path,_,last=simulate(field,pose,104*5)
    block=path[:104]
    assert (min(x for x,y,h,c in block),max(x for x,y,h,c in block))==(-15,-8)
    assert sum(1-2*r for x,y,h,r in block)==12 and last==(-18,-15,0)
    for k in range(5):
        assert path[104*k:104*k+104]==[(x-2*k,y-2*k,h,r) for x,y,h,r in block]
    # Max x of copy 3 is -14. Copy 4 is clear of both the original
    # field and copy 0. For any cell at most four consecutive copies hit.
    assert max(Counter((x,y) for x,y,h,r in path[:416]).values())==10
    rev=Counter((x,y) for x,y,h,r in early+path[:312])
    combined={z:rev[z]+len(PREFIX.get(z,[]))+len(visits(*z)) for z in rev if z[0]>=-13}
    assert max(combined.values())==32
    print('Reverse verified. Net +12 per 104. Combined visit bound 32.')

if __name__=='__main__':
    rows,field,pose=simulate(SEED,(0,0,0),2118)
    assert pose==(11,-7,0)
    PREFIX=defaultdict(list)
    for x,y,h,r in rows: PREFIX[x,y].append(r)
    assert len(PREFIX)==502 and max(x for x,y in PREFIX)<=14
    two=double(0)+double(1)
    assert simulate(field,pose,len(two))[0]==draw(pose,two)[0]
    TABLE=symbols()
    check_plane()
    check_switch()
    check_past()

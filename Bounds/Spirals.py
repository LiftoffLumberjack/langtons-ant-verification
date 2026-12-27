"""Verify the affine turn schedules and give an exact description of all omitted sites."""
from collections import Counter
from pathlib import Path
import json
if not __debug__:
    raise SystemExit("Enable Python assertions.")
here = Path(__file__).resolve().parent
boards = json.loads((here/'boards.json').read_text())
words = json.loads((here/'words.json').read_text())
V = words['32']
D = ((0,1),(1,0),(0,-1),(-1,0))
def draw(w,h):
    x = y = 0
    for b in w:
        assert b in 'RL'
        yield x,y
        h = (h+(1 if b=='R' else -1))%4
        x,y = x+D[h][0],y+D[h][1]
    yield x,y,h

def bound(plan,start,fixed):
    x,y,h = start
    sx,sy = 1,-1
    R = 0
    for a,b,k in plan:
        assert a>=0 and b>=0 and int(k)>0
        dx,dy = D[h]
        A = list(draw(V,h))
        assert A.pop()==(4*dx,4*dy,h)
        for X,Y in A:
            f,j = (sx,sy) if dy else (sy,sx)
            w = dx+dy
            assert abs(f)==1 and abs(j)<=1 and abs(b+j*w)<=1
            R = max(R,abs((x+X)//4),abs((y+Y)//4))
        x,y = x+4*a*dx,y+4*a*dy
        sx,sy = sx+b*dx,sy+b*dy
        assert max(abs(sx),abs(sy))==1
        A = list(draw(fixed[str(k)],h))
        X,Y,h = A.pop()
        x0,y0 = x,y
        for i,j in A:
            R=max(R,abs((x0+i)//4),abs((y0+j)//4))
        x,y=x+X,y+Y
    assert (x,y,h)==(start[0]+4,start[1]-4,start[2])
    assert (sx,sy)==(1,-1)
    return R

def verify(item):
    marks,t,plan=item
    black={tuple(p)for p in marks}
    assert len(black)==len(marks)
    fixed=words
    x=y=h=0
    seen=set()
    for _ in range(t):
        p=x,y
        seen.add(p)
        h=(h+(-1 if p in black else 1))%4
        black.symmetric_difference_update((p,))
        x,y=x+D[h][0],y+D[h][1]
    assert h==0 and x>0 and y<0
    R=bound(plan,(x,y,h),fixed)
    R=max(R,max(abs(z//4)for p in seen|black for z in p))
    K=1+2*R+max(a for a,b,k in plan)
    T=2*K+R
    for n in range(T+1):
        word=''.join(V*(a+n*b)+fixed[str(k)]for a,b,k in plan)
        for ch in word:
            p=x,y
            seen.add(p)
            if p in black:
                assert ch=='L',(p,n,ch)
                h=(h-1)%4
                black.remove(p)
            else:
                assert ch=='R',(p,n,ch)
                h=(h+1)%4
                black.add(p)
            x,y=x+D[h][0],y+D[h][1]
    omitted=[];rays=[]
    for X in range(-2*K,2*K+1):
        for Y in range(-2*K,2*K+1):
            m=min(abs(X),abs(Y))
            g=max(abs(X),abs(Y))-m
            if m>K or g>K:
                continue
            for x in range(4*X,4*X+4):
                for y in range(4*Y,4*Y+4):
                    if (x,y) in seen:continue
                    assert g<K,('unexpected axial ray',X,Y,x,y)
                    if m<K:omitted.append((x,y))
                    else:rays.append([x,y,4 if X>0 else -4,4 if Y>0 else -4])
    # Pull each ray back by its own step while its predecessor is an isolated omission.
    pts=set(omitted)
    for r in rays:
        while (r[0]-r[2],r[1]-r[3]) in pts:
            r[0]-=r[2];r[1]-=r[3];pts.remove(tuple(r[:2]))
    rays.sort()
    return dict(R=R,K=K,last_lap=T,exceptions=sorted(pts),rays=rays)

if __name__=='__main__':
    for label,item in boards.items():
        ans=verify(item)
        print(label,json.dumps(ans,separators=(',',':')),flush=True)

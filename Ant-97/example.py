"""Independent set-based Python check of the two placements at n=83."""
if not __debug__: raise SystemExit('Enable assertions')

def check(L):
    n=83
    H=n-L
    q=(4*L-1,-4*n-24)
    C=256*n*n+3064*n+32*L+8729
    if L==44:
        T=4622*L+5586*H+436587
        expected=(-4*n-39,123,0)
    else:
        assert L==46
        T=3602*L+3774*H+149006
        expected=(-11,-4*n-38,3)
    start=C+T
    black={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),
           (-7,-8),(-6,-7),(-6,-6),(4,1),(0,6),q}
    x=y=h=0
    dx,dy=(0,1,0,-1),(1,0,-1,0)
    reads=[]
    for t in range(start+104):
        z=x,y
        if t<=C: assert (z==q)==(t==C)
        if t==start-1: previous=x,y,h
        if t==start:
            assert (x,y,h)==expected
            before=black.copy()
        if t>=start: reads.append((x,y,h))
        if z in black:
            black.remove(z)
            h=(h-1)%4
        else:
            black.add(z)
            h=(h+1)%4
        x+=dx[h]
        y+=dy[h]
    assert (x+2,y+2,h)==expected
    x,y,h=reads[-1]
    assert (x+2,y+2,h)!=previous
    # Points on a union of southwest rays share x-y and x mod 2,
    # and have x no larger than the greatest starting x in that class.
    ends={}
    for x,y,h in reads:
        key=x-y,x%2
        ends[key]=max(x,ends.get(key,x))
    for x,y in before ^ {(a+2,b+2) for a,b in black}:
        key=x-y,x%2
        assert key not in ends or x>ends[key]
    print(L,H,*q,C,T,start,*expected,flush=True)
    return start

if __name__=='__main__':
    print('L H qx qy C T onset x y heading')
    delta=check(44)-check(46)
    assert delta==1812*83+253013==403409
    print('PASS onset difference',delta)

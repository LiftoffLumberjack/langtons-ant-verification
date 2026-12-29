"""Separate direct checks just outside the conjectured bounds, with unbounded coordinates."""
if not __debug__: raise SystemExit('Enable Python assertions')

def check(L,H):
    n=L+H
    q=(4*L-1,-4*n-24)
    C=256*n*n+3064*n+32*L+8729
    T=4622*L+5586*H+436587
    when=C+T
    black={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),
           (-7,-8),(-6,-7),(-6,-6),(4,1),(0,6),q}
    dx=(0,1,0,-1)
    dy=(1,0,-1,0)
    x=y=d=0
    back=[None]*104
    last=-1
    for t in range(when+105):
        z=(x,y)
        assert t>C or (z==q)==(t==C)
        if t==when:
            start=x,y,d
            assert start!=(-4*n-39,123,0)
            before=black.copy()
        if t>=104 and back[t%104]!=(x-2,y+2,d): last=t-104
        if t==when+104: break
        back[t%104]=x,y,d
        if z in black:
            black.remove(z)
            d=(d-1)%4
        else:
            black.add(z)
            d=(d+1)%4
        x+=dx[d]
        y+=dy[d]
    assert (x-2,y+2,d)==start
    assert 0<=last<when
    # Symmetric difference between the first board and the pulled-back end board.
    # On each read ray, compare all cells that could differ.
    diff=before ^ {(a-2,b+2) for a,b in black}
    limits={}
    for a,b,h in back:
        key=a+b,a%2
        limits[key]=min(a,limits.get(key,a))
    for a,b in diff:
        key=a+b,a%2
        assert key not in limits or a<limits[key]
    print(L,H,C,when,*start,2,-2,last+1,flush=True)

if __name__=='__main__':
    print('L H C predicted_time x y heading dx dy actual_onset')
    check(40,37)
    check(44,35)

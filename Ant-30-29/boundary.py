"""Three separate set-based walks. Include both immediate obstructions."""
if not __debug__: raise SystemExit('Enable assertions')
def verify(l,h):
    n=l+h
    q=(4*l-1,-4*n-24)
    C=256*n*n+3064*n+32*l+8729
    T=3602*l+3774*h+149006
    expected=(-11,-4*n-38,3)
    target=C+T
    black={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),
           (-7,-8),(-6,-7),(-6,-6),(4,1),(0,6),q}
    x=y=d=0
    dx,dy=(0,1,0,-1),(1,0,-1,0)
    reads=[]
    for t in range(target+104):
        z=x,y
        if t<=C: assert (z==q)==(t==C)
        if t==target-1: previous=x,y,d
        if t==target: before=black.copy()
        if t>=target: reads.append((x,y,d))
        if z in black:
            black.remove(z)
            d=(d-1)%4
        else:
            black.add(z)
            d=(d+1)%4
        x+=dx[d]
        y+=dy[d]
    p=reads[0]
    print(l,h,*q,C,target,*p,x,y,d,flush=True)
    if l<30 or h<29:
        assert p!=expected
        return
    assert p==expected and (x+2,y+2,d)==expected
    x,y,d=reads[-1]
    assert (x+2,y+2,d)!=previous
    ends={}
    for x,y,d in reads:
        key=x-y,x%2
        ends[key]=max(x,ends.get(key,x))
    for x,y in before ^ {(a+2,b+2) for a,b in black}:
        key=x-y,x%2
        assert key not in ends or x>ends[key]
if __name__=='__main__':
    print('L H qx qy C predictedOnset x y heading x104 y104 heading104')
    for case in [(30,29),(26,29),(30,27)]: verify(*case)

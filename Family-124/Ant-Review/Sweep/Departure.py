"""Direct replay until the first site outside radius 640."""
from joins import S,holes
if not __debug__:raise RuntimeError('Enable assertions.')
x=y=h=t=0
b=set(S)
while max(abs(x),abs(y))<=640:
    q=x,y
    assert q not in holes
    h=(h+1+2*(q in b))%4
    b^={q}
    x+=(0,1,0,-1)[h]
    y+=(1,0,-1,0)[h]
    t+=1
print(t,x,y,h)

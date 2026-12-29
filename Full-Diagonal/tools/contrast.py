"""Independent short simulations of neighboring boards. No Lean build required."""
from pathlib import Path
seed = {tuple(map(int, line.split())) for line in Path(__file__).with_name("seed").read_text().splitlines()}
assert len(seed)==13

def walk(a):
    black=seed | {(a,a+54),(a+1,a+56),(a+5,a+59)}
    x=y=u=0
    v=1
    while True:
        p=(x,y)
        left=p in black
        yield (x,y,u,v,'L' if left else 'R')
        if left:
            black.remove(p)
            u,v=-v,u
        else:
            black.add(p)
            u,v=v,-u
        x+=u
        y+=v

def compare(x,y):
    first=16*x*x+1826*x+(51720 if x%4==0 else 51688)
    a,b=walk(x),walk(y)
    for t in range(first):
        if next(a)!=next(b):
            raise RuntimeError(f"Unexpected difference at move {t}")
    p,q=next(a),next(b)
    if p!=(x,x+54,0,1,'L') or q!=(x,x+54,0,1,'R'):
        raise RuntimeError((p,q))
    print(f"x={x} vs x={y} agree for {first:,} moves, then L vs R at ({x},{x+54})")

if __name__=='__main__':
    for x in (12,14,24,26,100,102):
        compare(x,x-1)
        compare(x,x+1)

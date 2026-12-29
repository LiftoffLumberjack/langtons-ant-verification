"""Rebuild both proofs and verify the published-inventory comparison. No network access."""
from pathlib import Path
import csv
from hashlib import sha256
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
import inventory
if not __debug__: raise SystemExit('Run without -O')
root=Path(__file__).resolve().parent
base=root/'baseline'

def run(cmd,cwd=root):
    return subprocess.run(cmd,check=True,cwd=cwd,stdout=subprocess.PIPE,text=True).stdout

def integrity():
    for line in (root/"SHA256SUMS").read_text().splitlines():
        digest,name=line.split("  ",1)
        assert sha256((root/name).read_bytes()).hexdigest()==digest,name

def first():
    for stem,receipt in [('exceptions','exceptions.txt'),('FirstReads','first-reads.txt')]:
        actual=run([sys.executable,'-B',stem+'.py'],base)
        assert actual.splitlines()==(base/receipt).read_text().splitlines()
    print(run([sys.executable,'-B','-c',"""
import FirstReads as f
assert f.index[11,0,10] == (-1,-24,0,-4,4,0,4,1,0)
assert f.first(11,0,10,1,1,32,1,0) == (True,127,-280,4,-4)
# For each variable word the ratio in its copy index is a nontrivial monomial.
# Velocities at the two endpoints lie on the indicated grid.
for x,y,dx,dy,ex,ey,a,b,row,fixed,i,bit in f.E.templates(f.words):
    if not fixed: assert abs(ex)+abs(ey)==4
    for v in (dx,dy,dx+b*ex,dy+b*ey): assert v in {-4,0,4}
assert sum(32*a+k for a,b,k in f.E.PLAN[:11])==2643
assert sum(32*b for a,b,k in f.E.PLAN[:11])==480
print("PASS baseline, uniform first read and endpoint velocities")
"""],base).strip(),flush=True)

def certificates():
    wanted={(144,h,18488,22344) for h in (127,129)}
    wanted.update((l,h,0,22344) for l in range(44,144,4) for h in (127,129))
    wanted.update((144,h,18488,0) for h in range(37,127,2))
    lines=(root/'Strips.txt').read_text().splitlines()
    assert lines[-1]=='PASS 97 certificates, 3822 contact boards including bases'
    total=0
    for line in lines[1:-1]:
        l,h,t,a,b,x,y,d,end,B,offset,boards=map(int,line.split())
        wanted.remove((l,h,a,b))
        assert t==4622*l+5586*h+436587
        assert (x,y,d)==(-4*(l+h)-39,123,0) and end-t>=104
        assert B==(55 if h<=45 or h%4==3 else 60)
        assert offset==(218 if h<=45 else 250)
        assert boards==(26 if a else 1)*(26 if b else 1)
        total+=boards
    assert not wanted and total==3822
    print("PASS 2 grids, 50 fixed-L and 45 fixed-H certificates",flush=True)

def finite():
    corner={(l,h) for l in range(44,144,4) for h in range(37,127,2)}
    assert len(corner)==1125
    cross={(l,h) for l in (44,140,144,264) for h in (37,125,127,129,287)}-corner
    assert len(cross)==16
    misses={(40,37):(493,-517,0),(44,35):(4247,-4525,0)}
    expected=corner|cross|set(misses)
    with (root/'Corner.csv').open(newline='') as f:
        for r in csv.DictReader(f):
            l,h,qx,qy,c,t,u,x,y,d=map(int,list(r.values())[:-1])
            expected.remove((l,h))
            n=l+h
            assert (qx,qy)==(4*l-1,-4*n-24)
            assert c==256*n*n+3064*n+32*l+8729
            assert t==4622*l+5586*h+436587 and u==c+t
            if (l,h) in misses:
                assert r['result']=='miss' and (x,y,d)==misses[l,h] and (x,y,d)!=(-4*n-39,123,0)
            else: assert (x,y,d)==(-4*n-39,123,0) and r['result']=='pass'
    assert not expected
    print("PASS 1125 corner cases, 16 cross-checks, 2 boundary failures as expected",flush=True)

def boundary(execute):
    data=(root/'boundary.txt').read_text().splitlines()
    assert data[1:]==['40 37 1763761 2591910 493 -517 0 2 -2 2583332',
                      '44 35 1849889 2685354 4247 -4525 0 2 -2 2468412']
    if execute:
        assert run([sys.executable,'-B','boundary.py']).splitlines()==data
    print("PASS boundary records, drift (+2,-2)",flush=True)

def rebuild():
    with TemporaryDirectory() as d:
        for stem,suffix in [('Strips','.txt'),('Corner','.csv')]:
            print('Rebuilding',stem,flush=True)
            exe=str(Path(d)/stem)
            run([os.environ.get('CXX','c++'),'-std=c++17','-O3',stem+'.cpp','-o',exe])
            assert run([exe]).splitlines()==(root/(stem+suffix)).read_text().splitlines(),stem

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--records']): raise SystemExit('usage: python3 -B replay.py [--records]')
    integrity()
    if len(sys.argv)==1:
        first()
        rebuild()
    else: print('Records only. No simulation or proof search in this mode.')
    boundary(len(sys.argv)==1)
    certificates()
    finite()
    for name,data in inventory.apply().items(): assert (inventory.base/name).read_bytes()==data,name
    print("PASS")

"""Rebuild both proofs and verify the published-inventory comparison. No network access."""
from pathlib import Path
import csv
from hashlib import sha256
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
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

def rebuild():
    with TemporaryDirectory() as tmp:
        for name in ('Finite','Strips'):
            print('Rebuilding and running',name,flush=True)
            exe=str(Path(tmp)/name)
            run([os.environ.get('CXX','c++'),'-O3','-std=c++17',name+'.cpp','-o',exe])
            assert run([exe]).splitlines()==(root/(name+'.csv')).read_text().splitlines(),name

def verify_cases():
    from inventory import read,nums
    required={(146,h,14408,15096) for h in (127,129)}
    required.update((l,h,0,15096) for l in range(34,146,4) for h in (127,129))
    required.update((146,h,14408,0) for h in range(33,127,2))
    assert len(required)==105
    count=0
    for r in read('Strips.csv'):
        l,h,t,a,b,x,y,d,stop,boards=nums(r,'L H T addedL addedH x y heading stop boards')
        required.remove((l,h,a,b))
        assert (x,y,d)==(-11,-4*(l+h)-38,3)
        assert t==3602*l+3774*h+149006 and stop>=t+104
        assert boards==(10 if a else 1)*(26 if b else 1)
        count+=boards
    assert not required and count==2446
    print('PASS 105 strip certificates and 2446 board instances')
    corner={(l,h) for l in range(34,146,4) for h in range(33,127,2)}
    samples={(r['source_row'],int(r['L'])+j*int(r['dL']),int(r['H'])+j*int(r['dH']))
             for r in read('resolved.csv') for j in (0,10)}
    pts={(l,h) for _,l,h in samples}
    assert len(pts)==len(samples)==194 and len(pts-corner)==128
    expected=corner|pts|{(l,h) for l in (146,150,186) for h in (127,129,169)}
    assert len(expected)==1453 and len(corner)==1316
    for r in read('Finite.csv'):
        l,h,qx,qy,c,t,onset,x,y,d=nums(r,'L H qx qy C T onset x y heading')
        expected.remove((l,h))
        n=l+h
        assert l%4==2 and h%2 and l>=34 and h>=33
        assert (qx,qy)==(4*l-1,-4*n-24)
        assert c==256*n*n+3064*n+32*l+8729
        assert t==3602*l+3774*h+149006 and onset==c+t
        assert (x,y,d)==(-11,-4*n-38,3)
    assert not expected
    print('PASS 1316 finite pairs plus 137 distinct extra checks')
    prefixes=set()
    for r in read('resolved.csv'):
        l,h,dl,dh,k,sl,sh=nums(r,'L H dL dH finite_prefix strip_L strip_H')
        for j in range(k):
            p=(l+j*dl,h+j*dh)
            assert p in corner
            prefixes.add(p)
        assert (sl,sh)==(l+k*dl,h+k*dh)
        assert (sl==146 and 33<=sh<127 and (dl,dh)==(4,0)) or (
            34<=sl<146 and sh>=127 and (dl,dh)==(0,4))
    assert len(prefixes)==484
    print('PASS all 484 early terms in the direct cases, all 97 remainders in the strips')

def check_inputs():
    # Exact files from d1d49ab4aa6528bc9ac6e010366dc789dd5da144
    for name,digest in {
      'remaining.csv':'8a6a8340d0ded4b9025076a023f42985faa49f782c2459403c630ef9212da396',
      'status-new.csv':'60ce2f209d0158db5c0f06d50f1ac27bf45fb2bc5b12d2b93bddbdbee14a7fdb',
      'tails-new.csv':'7207ef139e413805101f2d0d7713bc6956506e6a9be1012cc50dc26d8a0bd444'
    }.items(): assert sha256((root/name).read_bytes()).hexdigest()==digest

if __name__=='__main__':
    import inventory
    if sys.argv[1:] not in ([],['--records']): raise SystemExit('usage: python3 -B replay.py [--records]')
    integrity()
    check_inputs()
    if len(sys.argv)==1:
        first()
        rebuild()
        assert run([sys.executable,'-B','example.py']).splitlines()==(root/'example.txt').read_text().splitlines()
        print('PASS two independent walks from move zero at n=83',flush=True)
    else: print('Records only, no new simulations or baseline proof checks')
    inventory.verify()
    verify_cases()
    print('PASS')

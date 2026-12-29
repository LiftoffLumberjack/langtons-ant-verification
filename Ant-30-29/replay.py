"""Self-contained replay. Python 3.9+, C++17. No network needed."""
from pathlib import Path
import sys,os,math,tempfile,hashlib,subprocess
from predict import root,rows,contact,delay,lookup,extend,rays
if not __debug__: raise SystemExit('Enable assertions')
base=root/'baseline'
def run(cmd,cwd=root,data=None):
    return subprocess.run(cmd,cwd=cwd,input=data,check=True,stdout=subprocess.PIPE).stdout
def same(file,data):
    assert file.read_bytes().splitlines()==data.splitlines(),file
    print('Reproduced',file.name,flush=True)
def first():
    for source,receipt in [('exceptions','exceptions.txt'),('FirstReads','first-reads.txt')]:
        same(base/receipt,run([sys.executable,'-B',source+'.py'],base))
    same(root/'templates.txt',run([sys.executable,'-B','template.py']))
    sys.path.insert(0,str(base))
    import FirstReads as f
    from joins import heads,edge
    assert f.index[11,0,10]==(-1,-24,0,-4,4,0,4,1,0)
    assert heads[11,0,10]==(1,0) and edge<=32
    assert len(f.E.PLAN)==12
    for x,y,dx,dy,ex,ey,a,b,row,fixed,i,bit in f.E.templates(f.words):
        if not fixed: assert abs(ex)+abs(ey)==4
        for v in (dx,dy,dx+b*ex,dy+b*ey):assert v in {-4,0,4}
        assert max(map(abs,(x,y,x+ex*(a-1),y+ey*(a-1))))<=32
    assert sum(32*a+k for a,b,k in f.E.PLAN[:11])==2643
    assert sum(32*b for a,b,k in f.E.PLAN[:11])==480
    f.N=59
    assert f.first(11,0,10,1,1,30,1,0)==(True,119,-260,4,-4)
    for l,h,a,b,*_ in rays():
        f.N=l+h
        assert f.first(11,0,10,a+b,0,l,a,0)==(True,4*l-1,-4*f.N-24,4*a,-4*(a+b))
    print('PASS uniform first contact and support bounds',flush=True)
def positive():
    cases={(146,h,14408,15096) for h in (127,129)}
    cases.update((l,h,0,15096) for l in range(30,146,4) for h in (127,129))
    cases.update((146,h,14408,0) for h in range(29,127,2))
    assert len(cases)==109
    total=0
    for l,h,t,a,b,x,y,d,stop,m in rows('Strips'):
        cases.remove((l,h,a,b))
        assert (x,y,d)==(-11,-4*(l+h)-38,3)
        assert t==delay(l,h) and stop>=t+104
        assert m==(10 if a else 1)*(26 if b else 1)
        total+=m
    assert not cases and total==2518
    corner={(l,h) for l in range(30,146,4) for h in range(29,127,2)}
    expected=corner|{(l,h) for l in (30,34,142,146,150) for h in (29,31,33,125,127,129,131,133)}
    expected.update((l,h) for l in (30,146,218) for h in (29,31,143))
    assert len(expected)==1454 and len(corner)==1421
    for l,h,qx,qy,c,t,onset,x,y,d in rows('Finite'):
        expected.remove((l,h))
        assert (qx,qy)==(4*l-1,-4*(l+h)-24)
        assert c==contact(l,h) and t==delay(l,h) and onset==c+t
        assert (t,x,y,d,-2,-2)==lookup(l,h)
    assert not expected
    print('PASS 109 positive certificates with',total,'boards and 1421 direct cases plus 33 extras')
def negative():
    pts={(l,h) for l in range(2,147,4) for h in range(1,162,2) if l<30 or h<29}
    assert len(pts)==987
    diffs=[]
    for l,h,c,t,x,y,d,u,v,j in rows('Outside'):
        pts.remove((l,h))
        diffs.append((abs(t-delay(l,h)),l,h))
        assert c==contact(l,h) and t!=delay(l,h) and 0<t<=j-104
        assert abs(u)==abs(v)==2 and d in range(4)
        assert (t,x,y,d,u,v)==lookup(l,h)
    assert not pts
    assert min(diffs)==(92,66,27) and sum(w==92 for w,*_ in diffs)==1
    assert len(rays())==32
    overlaps=set()
    # Cover the exterior above the direct rectangle, one whole line at a time.
    lines={(0,l):[] for l in range(2,30,4)}
    lines.update({(1,h):[] for h in range(1,29,2)})
    for r in rays():
        l,h,a,b,t,s,u,v,x,y,d,i,j,margin,stop,nc=r
        assert l>0 and h>0 and a>=0 and b>=0 and bool(a)!=bool(b)
        assert abs(u)==abs(v)==2 and margin>0 and 0<t<=stop-104
        # Does the affine time difference ever vanish at an integer k >= 0?
        c=t-delay(l,h);m=s-3602*a-3774*b
        assert abs(c)>=3060 and c*m>0
        f=int(a!=0)
        lines[f,(l,h)[f]].append(((h,l)[f],a+b))
        for k in range(1+(161 if b else 146)//(a+b)):
            L,H=l+k*a,h+k*b
            if L>146 or H>161:break
            if L%4==2 and H%2==1:
                assert lookup(L,H)==extend(r,k)
                overlaps.add((L,H))
    for (axis,fixed),progressions in lines.items():
        first,step=(150,4) if axis else (163,2)
        assert progressions and all(0<z<first for z,w in progressions)
        period=math.lcm(step,*(w for z,w in progressions))
        for value in range(first,first+period,step):
            assert sum((value-z)%w==0 for z,w in progressions)==1
    print('PASS 987 exterior simulations, 32 rays over 21 lines,',len(overlaps),'matching overlaps')
    assert len(overlaps)==473
    assert sum(r[-1] for r in rays())==552
    print('PASS sharp minimum exterior error of 92 moves only at L=66, H=27')
def rebuild():
    from stress import trial
    same(root/'stress.csv',trial())
    same(root/'boundary.txt',run([sys.executable,'-B','boundary.py']))
    with tempfile.TemporaryDirectory() as work:
        for stem in ['Exterior','Finite','Strips','Outside']:
            print('Compiling and running',stem,flush=True)
            exe=str(Path(work)/stem)
            run([os.environ.get('CXX','c++'),'-std=c++17','-O3',stem+'.cpp','-o',exe])
            data=(root/'cuts.txt').read_bytes() if stem=='Exterior' else None
            same(root/(stem+'.csv'),run([exe],data=data))
if __name__=='__main__':
    if sys.argv[1:] not in ([],['--records']):raise SystemExit('usage: python3 -B replay.py [--records]')
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
    positive()
    negative()
    if len(sys.argv)==1:first();rebuild()
    else:print('Records only. No simulations or baseline checks repeated.')
    print('PASS')

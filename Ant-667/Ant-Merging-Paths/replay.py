"""Rebuild the computational argument. Python 3.9+ with C++17. Lean optional."""
import argparse,csv,hashlib,os,pathlib,re,subprocess,sys,tempfile
from predict import contact, delay, pair
if not __debug__:raise SystemExit("Enable assertions")
root=pathlib.Path(__file__).resolve().parent
base=root/'baseline'
def run(cmd,cwd=root):
    return subprocess.run(cmd,cwd=cwd,check=True,stdout=subprocess.PIPE).stdout
def same(path,data):
    assert path.read_bytes().splitlines()==data.splitlines(),path
    print("Reproduced",path.name,flush=True)
def rows(stem):
    with (root/(stem+'.csv')).open() as f:
        r=csv.reader(f);next(r)
        for line in r:yield tuple(map(int,line))
def hashes():
    for line in (root/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        assert hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name
    print("PASS file checksums",flush=True)
def records():
    reps={(146,h,14408,15096) for h in (127,129)}
    reps.update((l,h,0,15096) for l in range(30,146,4) for h in (127,129))
    reps.update((146,h,14408,0) for h in range(29,127,2))
    assert len(reps)==109
    seeds={(l,h) for l,h,_,_ in reps}
    total=0
    for l,h,t,i,j,x,y,d,stop,m in rows('Strips'):
        reps.remove((l,h,i,j))
        assert (x,y,d)==(-11,-4*(l+h)-38,3) and t==delay(l,h)
        assert 0<t-38*l-1605 and t+104<=stop
        assert m==(10 if i else 1)*(26 if j else 1)
        total+=m
    assert not reps and total==2518
    corner={(l,h) for l in range(30,146,4) for h in range(29,127,2)}
    extras={(l,h) for l in (30,34,142,146,150) for h in (29,31,33,125,127,129,131,133)}
    extras.update((l,h) for l in (30,146,218) for h in (29,31,143))
    expected=corner|seeds|extras
    assert len(corner)==1421 and len(expected)==1551 and len(seeds)==109
    for l,h,x,y,c,t,o,u,v,d in rows('Finite'):
        expected.remove((l,h))
        assert (x,y)==(4*l-1,-4*(l+h)-24)
        assert c==contact(l,h) and t==delay(l,h) and o==c+t
        assert (u,v,d)==(-11,-4*(l+h)-38,3)
    assert not expected
    pairs=list(rows('Pairs'))
    assert len(pairs)==len(set(pairs))==12
    for row in pairs:assert row==pair(*row[:3])
    print("PASS 1421 direct cases, 109 representatives and 21 extra walks",flush=True)
    print("PASS 109 strip records with 2518 contact boards and 12 pair records",flush=True)
def first():
    for source,receipt in [('exceptions','exceptions.txt'),('FirstReads','first-reads.txt')]:
        same(base/receipt,run([sys.executable,'-B',source+'.py'],base))
    sys.path.insert(0,str(base))
    import FirstReads as f
    from joins import heads,edge
    assert f.index[11,0,10]==(-1,-24,0,-4,4,0,4,1,0)
    assert heads[11,0,10]==(1,0) and edge<=32
    assert len(f.E.PLAN)==12
    for x,y,dx,dy,ex,ey,a,b,row,fixed,i,bit in f.E.templates(f.words):
        if not fixed:assert abs(ex)+abs(ey)==4
        for v in (dx,dy,dx+b*ex,dy+b*ey):assert v in {-4,0,4}
        assert max(map(abs,(x,y,x+ex*(a-1),y+ey*(a-1))))<=32
    assert sum(32*a+k for a,b,k in f.E.PLAN[:11])==2643
    assert sum(32*b for a,b,k in f.E.PLAN[:11])==480
    f.N=59
    assert f.first(11,0,10,1,1,30,1,0)==(True,119,-260,4,-4)
    print("PASS first read and recurrence bounds for the entire domain",flush=True)
def rebuild():
    with tempfile.TemporaryDirectory() as folder:
        for stem in ['Finite','Strips','Pairs']:
            print('Compiling and running',stem,flush=True)
            exe=str(pathlib.Path(folder)/stem)
            run([os.environ.get('CXX','c++'),'-std=c++17','-O3',stem+'.cpp','-o',exe])
            same(root/(stem+'.csv'),run([exe]))
def lean():
    exe=os.environ.get('LEAN','lean')
    version=run([exe,'--version']).decode()
    print(version.strip(),flush=True)
    assert 'version 4.37.1,' in version
    source=(root/'Merge.lean').read_text()
    assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b',source)
    data=run([exe,'-DwarningAsError=true','Merge.lean'])
    names=['bounds','unique','cover','order','copyPose','clocks','exactMerge','classification']
    expected=["'Merge."+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    assert data.decode().splitlines()==expected
    same(root/'lean-audit.txt',data)
    print('PASS 8 Lean reports for the conditional results',flush=True)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--records',action='store_true',help='skip all trajectory checks')
    parser.add_argument('--lean',action='store_true',help='also recheck the formal component with Lean 4.37.1')
    opt=parser.parse_args()
    hashes();records()
    if opt.records:print('Stored data only. No ant trajectory checks run.')
    else:first();rebuild()
    if opt.lean:lean()
    else:print('Lean omitted. Use --lean to check the formal component.')
    print('PASS')

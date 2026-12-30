#!/usr/bin/env python3
"""Offline replay of the 667 theorem and all exterior-to-interior exceptions."""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from candidates import rows, target, candidate, other, stream
from instrument import ROOT, BASE, old as earlier, selected, source, cuts
from predict import contact,delay,lag,clocks,realize
if not __debug__:raise SystemExit('Python assertions must be enabled')
INNER=ROOT/'Ant-Merging-Paths'

def checksum():
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        h,n=line.split('  ',1)
        assert hashlib.sha256((ROOT/n).read_bytes()).hexdigest()==h,n
    print('PASS file checksums',flush=True)

def records():
    direct=rows('Finite667')
    rays=rows('Rays667')
    assert len(direct)==len(selected('Outside'))==133
    assert len(rays)==len(selected('Exterior'))==4
    positive=set()
    for r,old in zip(direct,selected('Outside')):
        b,e,C,t,x,y,h,stop,available,inc,margin,nc,count,S,R,diff=r
        assert old==(b,e,C,t,x,y,h,-2,-2,stop)
        assert (available,inc,margin,nc)==(t,0,0,0)
        if target(b,e):positive.add((b,e))
    expected={(b,e) for e,start in [(27,34),(21,58)] for b in range(start,147,4)}
    assert positive==expected and len(positive)==52
    short={(b,e) for b,e in positive if b<(74 if e==27 else 78)}
    assert len(short)==15
    for r in direct+rays:
        b,e,C,t,x,y,h,stop,available,inc,margin,nc,count,S,R,diff=r
        assert C==contact(b,e) and 0<t<=stop-104 and S-R==diff and R==2814
        if target(b,e):
            assert candidate(r)==b+e and count==772 and t==delay(b,e)
            assert (x,y,h)==(-11,-4*(b+e)-38,3) and available>=668
        else:assert count==0
    print('PASS 15 starts, 37 overlaps, 772 matching poses plus the disagreement on every target example',flush=True)
    # J = sum(x-y). The forced interior parameter m is (J-2814)/416.
    # Each ray entry gives its intercept and slope, with no bound on k.
    formulas={}
    for r,old in zip(rays,selected('Exterior')):
        b,e,C,t,x,y,h,stop,available,inc,margin,nc,count,S,R,diff=r
        db,de=old[2:4]
        sx,sy=old[11:13]
        assert old==(b,e,db,de,t,inc,-2,-2,x,y,h,sx,sy,margin,stop,nc)
        assert margin>0 and available>=1 and diff%416==0 and (sx-sy)%4==0
        formulas[b,e]=(b+e+diff//416,(sx-sy)//4)
        if target(b,e):
            assert (db,de,sx,sy,nc)==(4,0,0,-16,14)
            assert inc==delay(b+4,e)-delay(b,e)
            assert (available,margin)==((3750,60) if e==27 else (3714,59))
        v=next(v for v in direct if v[:2]==(b,e))
        assert r[:7]==v[:7] and r[12:]==v[12:]
    assert formulas=={(74,25):(-25,0),(78,21):(99,4),(74,27):(101,4),(26,95):(120,8)}
    assert list(other())==[(22,37,85),(38,21,59),(38,23,61),(50,21,71),(54,21,75)]
    exceptions=rows('Other')
    assert [r[:3] for r in exceptions]==list(other())
    assert [r[5:7] for r in exceptions]==[(0,4860),(108,0),(4,0),(104,0),(4,0)]
    for b,e,m,c,t,i,j,x,y,h in exceptions:
        d=next(r for r in direct if r[:2]==(b,e))
        assert (c,t)==d[2:4] and min(i,j)==0 and max(i,j)>0
        assert (x,y,h)==(d[4:7] if j==0 else (-11,-4*m-38,3))
    print('PASS all 133 finite southwest cases and all 4 southwest rays, including 5 exceptional boards',flush=True)
    expected={(b,e,l) for e,start,base in [(27,34,74),(21,38,78)] for b in range(start,base,4)
              for l in range(30,b+e-28,4)}
    expected.update((b,e,l) for e,base,gap in [(27,74,4),(21,78,8)] for b in (base,base+4,122,166,214)
                    for l in (30,b-gap))
    successes=0
    for b,e,l,h,C,D,A,B,u,v,match,phase,p,q,x,y,d in rows('PairCheck'):
        expected.remove((b,e,l))
        assert b+e==l+h and C==contact(l,h) and D==contact(b,e)
        assert A==C+3602*l+3774*h+149006
        event=clocks(l,h,b,e)
        if target(b,e):
            successes+=1
            assert (phase,p,q)==(0,667,667) and B==D+delay(b,e)
            assert A-B==lag(l,b,e) and (A-B)%8==4
        else:
            assert B==D+next(r[3] for r in earlier('Outside') if r[:2]==(b,e))
        if match:
            assert match==1 and (u,v)==(-2,-2) and phase==p-q
            assert event==(C,D,A,B,A-p,B-q,x,y,d)
        else:assert event is None and (u,v)==(2,-2) and (b,e) in [(42,21),(46,21)]
    assert not expected and successes==115
    assert clocks(62,31,66,27)==(2509809,2509937,2999133,2998665,2998466,2997998,-13,-403,2)
    for j in range(-10004,10005,8):
        l,h,b,e=realize(j)
        assert lag(l,b,e)==j and clocks(l,h,b,e)[2]-clocks(l,h,b,e)[3]==j
    print('PASS 115 positive pairs, 15 boundary controls, examples and lag construction',flush=True)

def run(cmd,folder,**kw):
    return subprocess.run(cmd,cwd=folder,stdout=subprocess.PIPE,check=True,**kw).stdout
def same(name,data):
    assert (ROOT/name).read_bytes().splitlines()==data.splitlines(),name
    print('Reproduced',name,flush=True)
def fresh():
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        for stem,output in [('Exterior','Rays667'),('Outside','Finite667'),('Other','Other'),('PairCheck','PairCheck')]:
            src=ROOT/(stem+'.cpp')
            if stem in ('Exterior','Outside'):
                src=tmp/(stem+'.cpp')
                src.write_text(source(stem))
            exe=tmp/stem
            print('Compiling and running',stem,flush=True)
            run([os.environ.get('CXX','c++'),'-std=c++17','-O3','-I',str(ROOT),str(src),'-o',str(exe)],tmp)
            data=cuts() if stem=='Exterior' else stream() if stem=='Other' else b''
            same(output+'.csv',run([str(exe)],BASE,input=data))

def formal():
    exe=os.environ.get('LEAN','lean')
    assert 'version 4.37.1,' in run([exe,'--version'],ROOT).decode()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        env=dict(os.environ,LEAN_PATH=str(tmp))
        shutil.copyfile(INNER/'Merge.lean',tmp/'Merge.lean')
        run([exe,'-DwarningAsError=true','-o','Merge.olean','Merge.lean'],tmp,env=env)
        for name,log in [('Merger667','lean-audit667.txt'),('HighwayIndex','index-audit.txt')]:
            src=ROOT/(name+'.lean')
            assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b',src.read_text())
            shutil.copyfile(src,tmp/src.name)
            report=run([exe,'-DwarningAsError=true',src.name],tmp,env=env)
            assert report and all(line.endswith('depends on axioms: [propext, Classical.choice, Quot.sound]') for line in report.decode().splitlines())
            same(log,report)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    modes=p.add_mutually_exclusive_group()
    modes.add_argument('--records',action='store_true',help='stored results only, omit trajectory checks')
    modes.add_argument('--new-only',action='store_true',help='rerun new checks using the two earlier proofs as given')
    p.add_argument('--lean',action='store_true',help='also check the formal implications with Lean 4.37.1')
    opt=p.parse_args()
    checksum()
    records()
    for path in (BASE,INNER):
        cmd=[sys.executable,'-B','-u','replay.py']
        if opt.new_only or opt.records:cmd+=['--records']
        if path==INNER and opt.lean:cmd+=['--lean']
        print('Running',path.name,flush=True)
        subprocess.run(cmd,cwd=path,check=True)
    if opt.records:print('Records only. No simulations were run.')
    else:fresh()
    if opt.lean:formal()
    else:print('Lean omitted. Use --lean for the formal implications.')
    print('PASS')

if __name__=='__main__':main()

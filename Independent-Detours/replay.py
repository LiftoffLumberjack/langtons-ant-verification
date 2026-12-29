"""Check the sources and build in a fresh temporary tree. Lean 4.37.1 with Std."""
import argparse, hashlib, os, re, shutil, subprocess, tempfile, sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

ROOT=Path(__file__).resolve().parent
MODULES='Model Window Forever Region Family Timing Count Residue Information Result Composition Consequences Population Slots PairClock Catalogue Triangle Independent Audit'.split()
def require(condition,msg):
    if not condition: raise SystemExit(msg)
def check_sources():
    paths=set()
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        sha,name=line.split('  ',1)
        require(hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==sha,'Modified file '+name)
        paths.add(name)
    for path in ROOT.rglob('*.lean'):
        require(path.relative_to(ROOT).as_posix() in paths,'Unlisted source '+str(path))
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|ofReduceBool)\b',path.read_text()),'Disallowed source construct '+str(path))
    print('Manifest and Lean source scan passed.',flush=True)
def check_axioms(text):
    names=set(re.findall(r'^#print axioms (\S+)', (ROOT/'Audit.lean').read_text(), re.M))
    found=set()
    for line in text.strip().splitlines():
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        require(match,'Unexpected report '+line)
        name,deps=match.groups()
        got=set(deps.split(', ')) if deps else set()
        require(got<={'propext','Classical.choice','Quot.sound'},line)
        require(name not in found,'Duplicate theorem report')
        found.add(name)
    require(names and names==found,'Incomplete theorem audit')
    print('PASS:',len(found),'axiom reports.',flush=True)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--workers',type=int,default=2,choices=range(1,10))
    p.add_argument('--reuse-base',type=Path,metavar='DIRECTORY',
        help='Optional trusted local build with Thirteen/*.lean and corresponding .olean files. Reuse only Strip0 to Strip8. Omit for full source verification.')
    args=p.parse_args()
    check_sources()
    env=dict(os.environ,LEAN_PATH='.',LEAN_NUM_THREADS='1')
    version=subprocess.check_output(['lean','--version'],cwd=ROOT,env=env,text=True).strip()
    print(version,flush=True)
    require('version 4.37.1,' in version,'Use Lean 4.37.1')
    with tempfile.TemporaryDirectory() as temp:
        where=Path(temp)
        # Keep elan on the same Lean version when it runs outside the source tree.
        shutil.copy2(ROOT/'lean-toolchain',where/'lean-toolchain')
        (where/'Thirteen').mkdir()
        for path in ROOT.rglob('*.lean'):
            shutil.copy2(path,where/path.relative_to(ROOT))
        def build(m):
            print('Checking',m,flush=True)
            cmd=['lean','-s','65536','-DwarningAsError=true','-o',m+'.olean',m+'.lean']
            r=subprocess.run(cmd,cwd=where,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if r.stdout: print(r.stdout,end='',flush=True)
            require(r.returncode==0,'Failed '+m)
            if m=='Audit': check_axioms(r.stdout)
        for m in ['Core','Data','Tiles']:build('Thirteen/'+m)
        if args.reuse_base is None:
            with ThreadPoolExecutor(args.workers) as pool:
                list(pool.map(build,['Thirteen/Strip'+str(i) for i in range(9)]))
        else:
            print('Using trusted cached strips with matching source. This is a partial dependency rebuild.',flush=True)
            for src in (ROOT/'Thirteen').glob('*.lean'):
                other=args.reuse_base/'Thirteen'/src.name
                require(src.read_bytes()==other.read_bytes(),'Source mismatch '+str(other))
                if src.name.startswith('Strip'):
                    shutil.copy2(other.with_suffix('.olean'),where/'Thirteen'/(src.stem+'.olean'))
            for m in ['Core','Data','Tiles']:
                f='Thirteen/'+m+'.olean'
                require((where/f).read_bytes()==(args.reuse_base/f).read_bytes(),'Cached dependency differs '+f)
        for m in ['Thirteen/Checked','Thirteen/Original']+MODULES: build(m)
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Build from source in a fresh tree. No downloaded proof binaries for this project."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, os, re, subprocess, shutil, tempfile, time, hashlib, sys

ROOT = Path(__file__).resolve().parent
REQUIRED = {
    "Basic": "a839167a043eb453815c3b7337ea68bc541f7d306fda7629a98d786a731e0a98",
    "VisitSchedules": "07655e8971f1ad30d2e3464298101a6c7c65e3c7278dba462c8a21712b255971",
    "Period": "36b0a1165ecc5077e58ffd9963dce5131bd6cab98889bd4f2bcc263dab5ffab3",
}
def run(args, cwd, env):
    p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        print(p.stdout, file=sys.stderr, flush=True)
        raise SystemExit(f"Failed ({p.returncode}): {args}")
    return p.stdout

def check_sources(library):
    for name, sha in REQUIRED.items():
        path = library / 'LangtonAnt' / (name + '.lean')
        if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
            raise SystemExit(f"Source differs from the reviewed input: {path}")
    print('Shared library source fingerprints match.', flush=True)

def environment(library):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["LEAN_NUM_THREADS"] = "1"
    version = run(["lean","--version"],ROOT,env).strip()
    print(version, flush=True)
    if 'version 4.37.1,' not in version:
        raise SystemExit("Use Lean 4.37.1")
    if library:
        check_sources(library)
        print("Building the pinned shared library modules...", flush=True)
        subprocess.run(["lake","build","LangtonAnt.VisitSchedules","LangtonAnt.Period"],
                       cwd=library, env=env, check=True)
        paths = run(["lake","env","printenv","LEAN_PATH"], library, env).strip()
        env["LEAN_PATH"] = os.pathsep.join(str((library/part).resolve())
                                          for part in paths.split(os.pathsep) if part)
    return env

def audit(text, output):
    names = re.findall(r'^#print axioms (\S+)', text, re.M)
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    seen = set()
    for line in output.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",line)
        if not m:
            raise SystemExit("Unexpected Lean output: "+line)
        name, deps = m.groups()
        actual = set(deps.split(', ')) if deps else set()
        if name not in names or name in seen or actual - allowed:
            raise SystemExit("Unapproved or duplicate report: "+line)
        seen.add(name)
    if len(names)!=len(seen) or not names or set(names)!=seen:
        raise SystemExit("Missing axiom reports")
    print(output, end='')
    print(f"PASS: {len(seen)} axiom reports", flush=True)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument('--library',type=Path,help="Path to the pinned langton/lean directory")
    mode.add_argument('--standalone',action='store_true',help="Only the original statements and core audit")
    ap.add_argument('--jobs',type=int, choices=range(1,10), default=2,help='Concurrent strips, 1 to 9')
    opts=ap.parse_args()
    lib=opts.library.resolve() if opts.library else None
    env=environment(lib)
    with tempfile.TemporaryDirectory(prefix='check13-') as tmp:
        temp=Path(tmp)
        (temp/'Thirteen').mkdir()
        for src in (ROOT/'Thirteen').glob('*.lean'):
            shutil.copyfile(src,temp/'Thirteen'/src.name)
        shutil.copyfile(ROOT/'lean-toolchain',temp/'lean-toolchain')
        env['LEAN_PATH']=os.pathsep.join([tmp]+([env['LEAN_PATH']] if 'LEAN_PATH' in env else []))
        cmd=['lean','-j1','-DwarningAsError=true']
        def build(name):
            path='Thirteen/'+name
            t=time.monotonic()
            output=run(cmd+['-o',path+'.olean',path+'.lean'],temp,env)
            if output.strip():
                print(output)
            print(f"PASS {name} in {time.monotonic()-t:.1f} s", flush=True)
        for name in ('Core','Data','Tiles'):
            build(name)
        shutil.copyfile(ROOT/'Controls.lean',temp/'Controls.lean')
        run(cmd+['Controls.lean'],temp,env)
        print('PASS: positive and negative controls', flush=True)
        with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
            list(pool.map(build,['Strip'+str(i) for i in range(9)]))
        for name in ('Checked','Original'):
            build(name)
        def report(filename):
            shutil.copyfile(ROOT/filename,temp/filename)
            audit((temp/filename).read_text(),run(cmd+[filename],temp,env))
        report('AuditCore.lean')
        if lib:
            for name in ('Bridge','Consequences','Result'):
                build(name)
            report('Audit.lean')
        print('PASS: 648 tiles, 10368 symbolic cases. Mode:', 'shared' if lib else 'standalone')

if __name__=='__main__':
    main()

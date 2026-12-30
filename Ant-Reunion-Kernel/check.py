#!/usr/bin/env python3
"""Replay from source with Lean 4.37.1. No shell commands from dependencies."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parent
REV = 'a817e64c094b00a4a09d7b55290e222dbdd87295'
SOURCE = 'https://codeload.github.com/Aether-254/langtonsant/zip/' + REV
PREFIX = 'langtonsant-' + REV + '/research/ant-surgery-k1/Cert1/Cert1/'
LEAN = os.environ.get('LEAN', 'lean')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--jobs', type=int, default=1, help='maximum concurrent Lean processes')
parser.add_argument('--examples', action='store_true', help='offline proof of all examples and the general highway gap')
parser.add_argument('--cert1', type=Path, help='existing pinned GitHub ZIP, or folder containing Certified1.lean')
parser.add_argument('--prepare', action='store_true', help='check and prepare source files only')
parser.add_argument('--resume', action='store_true', help='reuse checked modules from this same local build')
args = parser.parse_args()
if not 1 <= args.jobs:
    parser.error('--jobs must be positive')
BASE = ROOT/'.replay'
SRC, OUT = BASE/'src', BASE/'olean'
LOG = BASE/'logs'
for p in [SRC,OUT,LOG]:
    p.mkdir(parents=True, exist_ok=True)

def digest(data):
    return sha256(data).hexdigest()

def install(rel, data, expected):
    if digest(data) != expected:
        raise ValueError('Source hash mismatch for '+rel)
    dest = SRC/rel
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)

def rows(file):
    return [line.split('  ', 1) for line in (ROOT/file).read_text().splitlines() if line]

for expected,rel in rows('sources.sha256'):
    install(rel, (ROOT/rel).read_bytes(), expected)

if not args.examples:
    path = args.cert1 or BASE/'aether.zip'
    if not path.exists() and args.cert1 is None:
        print('Fetching the pinned upstream certificate from GitHub.', flush=True)
        part = path.with_suffix('.part')
        with urllib.request.urlopen(SOURCE, timeout=180) as response, part.open('wb') as out:
            shutil.copyfileobj(response, out)
        part.replace(path)
    if path.is_dir():
        for expected,rel in rows('cert1.sha256'):
            install(rel, (path/Path(rel).name).read_bytes(), expected)
    else:
        with zipfile.ZipFile(path) as archive:
            for expected,rel in rows('cert1.sha256'):
                install(rel, archive.read(PREFIX+Path(rel).name), expected)

if not args.examples:
    from fastwalk import checkpoints
    from zones import zone
    from rays import rays
    print('Generating exact checkpoints for kernel evaluation.',flush=True)
    checkpoints(SRC)
    zone(SRC)
    rays(SRC)
    for expected,rel in rows('generated.sha256'):
        if digest((SRC/rel).read_bytes())!=expected:
            raise ValueError('Generated source mismatch for '+rel)
graph = {}
def visit(name):
    if name in graph or name in ('Std','Init'):
        return
    src = SRC/(name.replace('.','/')+'.lean')
    deps = list(dict.fromkeys(re.findall(
        r'^(?:public )?import (?:all )?([A-Za-z0-9_.]+)',src.read_text(encoding='utf-8'),re.M)))
    for dep in deps:
        visit(dep)
    graph[name] = [d for d in deps if d in graph]

visit('CertifiedSpectrum' if args.examples else 'Complete')
print('Verified input hashes. Modules required:',len(graph), flush=True)
if args.prepare:
    sys.exit(0)

env = {**os.environ, 'LEAN_PATH':str(OUT), 'LEAN_NUM_THREADS':'1'}
version = subprocess.check_output([LEAN,'--version'],cwd=ROOT,env=env,text=True).strip()
print(version,flush=True)
if 'version 4.37.1,' not in version:
    raise SystemExit('Expected Lean 4.37.1')
keys = {}
def check(m):
    start = time.monotonic()
    path = Path(m.replace('.','/'))
    src = path.with_suffix('.lean')
    out = OUT/path.with_suffix('.olean')
    out.parent.mkdir(parents=True,exist_ok=True)
    flags = ['-j1','-s65536']
    if m.startswith(('WalkProof','RayProof','Cert1.Walks','Cert1.Rays')) or m=='ZonesFast':
        pass
    elif m.startswith(('Cert1.', 'AntSurgery.')):
        flags += ['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    else:
        flags += ['-DwarningAsError=true']
    stamp = digest((version+repr(flags)+''.join(keys[d] for d in graph[m])).encode()
                   + (SRC/src).read_bytes())
    record = LOG/(m+'.stamp')
    log = LOG/(m+'.txt')
    if (args.resume and record.exists() and out.exists() and log.exists()
        and record.read_text()==stamp+' '+digest(out.read_bytes())):
        return stamp, 'cached'
    if record.exists():
        record.unlink()
    cmd = [LEAN,*flags,'-o',str(out),str(src)]
    r = subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                       text=True,cwd=SRC,env=env)
    log.write_text(r.stdout, encoding='utf-8')
    if r.returncode or not out.exists() or 'sorryAx' in r.stdout:
        raise RuntimeError(m+' failed (see '+str(log)+')\n'+r.stdout[-2200:])
    record.write_text(stamp+' '+digest(out.read_bytes()))
    return stamp, str(round(time.monotonic()-start,1))+' s'

running = {}
with ThreadPoolExecutor(args.jobs) as pool:
    while len(keys) < len(graph):
        for name,deps in graph.items():
            if len(running) == args.jobs:
                break
            if name not in keys and name not in running.values() and all(d in keys for d in deps):
                running[pool.submit(check,name)] = name
        if not running:
            raise RuntimeError('Cyclic import')
        for future in wait(running,return_when=FIRST_COMPLETED)[0]:
            name = running.pop(future)
            keys[name],info = future.result()
            print(f'{len(keys):2d}/{len(graph)}  {name}  {info}',flush=True)

wanted = [
    'Reunion.alignment',
    'Reunion.actual_tail',
    'Reunion.highway_gap',
    'Reunion.full_iff',
    'Reunion.recurrent_eighteen',
    'Reunion.from_certificate',
    'Reunion.force_from_certificate',
    'Reunion.attain',
    'Reunion.all_examples',
    'Reunion.sharp',
    'Reunion.synchronized_example',
    'Reunion.spectrum_from_certificate',
    'Reunion.single_square_spectrum',
    'Reunion.checked_example',
    'Reunion.shared_values',
    'Reunion.sharp_separate',
    'Reunion.early',
    'Reunion.slide',
    'Reunion.finite_gap',
    'Reunion.witness_0',
    'Reunion.witness_1',
    'Reunion.witness_2',
    'Reunion.witness_3',
    'Reunion.witness_4',
    'Reunion.witness_5',
    'Reunion.witness_6',
    'Reunion.witness_7',
    'Reunion.witness_8',
    'Reunion.witness_9',
    'Reunion.witness_10',
    'Reunion.witness_11',
    'Reunion.witness_12',
    'Reunion.witness_13',
    'Reunion.witness_14',
    'Reunion.witness_15',
    'Reunion.witness_16',
    'Reunion.witness_17',
    'Reunion.witness_104',
]
if not args.examples:
    wanted += [
        'Cert1.all_one_square_highway',
        'Reunion.at_most_one',
        'Reunion.one_square_reunion',
        'Reunion.threshold',
        'Reunion.exact_spectrum',
        'Reunion.forbidden',
        'Reunion.one_square_lag',
        'Reunion.finite_reunion',
    ]
audit = SRC/'FinalAudit.lean'
audit.write_text('import '+('CertifiedSpectrum' if args.examples else 'Complete')+'\n'+
                 ''.join('#print axioms '+t+'\n' for t in wanted),encoding='utf-8')
res = subprocess.check_output([LEAN,'-j1','-s65536','-DwarningAsError=true',audit.name],
                              text=True,env=env,cwd=SRC,stderr=subprocess.STDOUT)
(BASE/'audit.txt').write_text(version+'\n'+res,encoding='utf-8')
upstream = set()
for name in wanted:
    match = re.search(r"'"+re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",res)
    if not match:
        raise SystemExit('Missing axiom report: '+name)
    used = set(map(str.strip,match[1].split(',')))
    extra = used - ALLOWED
    if extra:
        raise SystemExit('Unexpected axioms for '+name+': '+str(extra))
    print(name, sorted(used))
print('Kernel audit passed for all',len(wanted),'theorems.')

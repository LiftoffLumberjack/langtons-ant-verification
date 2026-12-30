"""Rebuild only the formal component. Set LEAN to a Lean 4.37.1 executable if needed."""
from pathlib import Path
import tempfile
import os
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
EXE = os.environ.get('LEAN', 'lean')
env = dict(os.environ)
env.setdefault('LEAN_NUM_THREADS','2')
version = subprocess.check_output([EXE,'--version'],cwd=ROOT,env=env,text=True)
print(version.strip(),flush=True)
if 'version 4.37.1,' not in version:
    raise SystemExit('Expected Lean 4.37.1')
with tempfile.TemporaryDirectory() as temp:
    folder = Path(temp)
    shutil.copyfile(ROOT/'lean-toolchain',folder/'lean-toolchain')
    env['LEAN_PATH'] = str(folder)
    for name in ['Geometry','Semantics','Divergence','Seventeen','Tails']:
        print('Checking',name,flush=True)
        shutil.copyfile(ROOT/'Lean'/(name+'.lean'),folder/(name+'.lean'))
        result = subprocess.run([EXE,'-s65536','-DwarningAsError=true','-o',
                                 name+'.olean',name+'.lean'],cwd=folder,env=env,
                                 text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,end='',flush=True)
        result.check_returncode()
        if ('depends on axioms' not in result.stdout or
            any(bad in result.stdout for bad in ['sorryAx','ofReduceBool','nativeDecide'])):
            raise SystemExit('Inspect the axiom output for '+name)
print('Lean checks passed.')

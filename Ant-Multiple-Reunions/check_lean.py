"""Rebuild the new conditional graph theorems with Lean 4.37.1, without downloads."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os,shutil,subprocess

root=Path(__file__).resolve().parent
exe=os.environ.get('LEAN','lean')
env=dict(os.environ)
env.setdefault('LEAN_NUM_THREADS','2')
version=subprocess.check_output([exe,'--version'],cwd=root,env=env,text=True)
print(version.strip(),flush=True)
if 'version 4.37.1,' not in version:
    raise SystemExit('Expected Lean 4.37.1')
with TemporaryDirectory() as temp:
    wd=Path(temp)
    shutil.copyfile(root/'lean-toolchain',wd/'lean-toolchain')
    env['LEAN_PATH']=str(wd)
    for name in ('GraphData','Meetings'):
        print('Checking',name,flush=True)
        shutil.copyfile(root/'Lean'/(name+'.lean'),wd/(name+'.lean'))
        r=subprocess.run([exe,'-s65536','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
                         env=env,cwd=wd,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(r.stdout,end='',flush=True)
        r.check_returncode()
        if name=='Meetings':
            if r.stdout.count('depends on axioms')!=9 or any(x in r.stdout for x in ['sorryAx','ofReduceBool','nativeDecide']):
                raise SystemExit('Check the axiom output.')
print('All nine graph theorem checks passed.')

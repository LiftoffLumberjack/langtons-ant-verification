#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reproduce all outputs in an isolated temporary directory."""
from pathlib import Path
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent

def same(data,file):
    if data.replace(b'\r\n',b'\n')!=(base/file).read_bytes().replace(b'\r\n',b'\n'):
        raise RuntimeError('Mismatch in '+file)

def main():
    with tempfile.TemporaryDirectory() as name:
        root=Path(name)
        def run(*args):
            print('Running',Path(args[0]).name,*[Path(f).name for f in args[1:]],flush=True)
            return subprocess.run(args,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
        def py(program,*args):
            result=run(sys.executable,'-B',str(base/(program+'.py')),*args)
            same(result.stdout,program+'-output.txt')
        def cpp(program,*args):
            binary=str(root/program)
            run('c++','-O3','-std=c++17',str(base/(program+'.cpp')),'-o',binary)
            result=run(binary,*args)
            if program=='survey':
                (root/'survey.csv').write_bytes(result.stdout)
                same(result.stdout,'survey.csv')
                same(result.stderr,'survey-output.txt')
            else:same(result.stdout,program+'-output.txt')
        py('check')
        py('lookup','--test')
        py('detours')
        py('strips')
        cpp('audit')
        cpp('survey','50','500000')
        py('rejoin')
        same((root/'detour-times.csv').read_bytes(),'detour-times.csv')
        cpp('replay',str(base/'Ant-Experiment.html'))
    print('PASS. All outputs and CSV tables reproduced.')

if __name__=='__main__':
    try:main()
    except subprocess.CalledProcessError as err:
        print(err.stderr.decode(errors='replace'),file=sys.stderr)
        raise

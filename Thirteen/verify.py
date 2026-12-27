#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Rebuild and check the 13-square covering example and optional exclusions."""
import argparse
import ast
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import atlas
import check13

HERE = Path(__file__).resolve().parent

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def integrity():
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ',1)
        require(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==digest,name)
    print("PASS  File digests", flush=True)

def compare():
    html=(HERE/'Thirteen-Squares.html').read_text()
    tables=json.loads(re.search(r'^const raw=(.*);$',html,re.M)[1])
    marks=json.loads(re.search(r'^const seeds=(.*);$',html,re.M)[1])
    src=(HERE/'ThirteenCover.lean').read_text()
    pts=ast.literal_eval(re.search(r'^def marks : List Pt := (.*)$',src,re.M)[1])
    require(len(pts)==len(set(pts))==13 and pts==atlas.seed==list(map(tuple,marks[0]))
            and set(pts)==check13.SEED,"different starting marks")
    data=re.findall(r'^   "([-0-9,:]+)"',src,re.M)
    require(len(data)==337 and [';'.join(data)]==tables,"viewer data")
    require(atlas.make(pts)==(6,data,12,8),"chart rebuild")
    print("PASS  Starting marks agree and all 337 chart rows were regenerated",flush=True)

def formal(lean):
    version=subprocess.check_output([lean,"--version"],text=True)
    print(version.strip(),flush=True)
    require("version 4.19.0," in version,"expected Lean 4.19.0")
    result=subprocess.check_output([lean,'ThirteenCover.lean'],cwd=HERE,text=True)
    require(result.strip()==(HERE/'ThirteenCover.log').read_text().strip(),
            "unexpected Lean dependency report")
    print("PASS  Lean and axiom log",flush=True)

def extra():
    folder=HERE/'changes'
    import importlib.util
    spec=importlib.util.spec_from_file_location('double_turn_check',folder/'turn.py')
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    pts=sorted(atlas.seed,key=lambda p:(-p[1],p[0]))
    require(pts==mod.MARKS,"double turn marks")
    mod.check()
    with TemporaryDirectory() as tmp:
        for name in ('replay20m','subsets','pair','replay'):
            exe=Path(tmp)/name
            src=(HERE if name=='replay20m' else folder)/(name+'.cpp')
            if name in ('pair','subsets','replay20m'):
                line=next(line for line in src.read_text().splitlines() if ' seed[]=' in line)
                cp=[(int(x),int(y)) for x,y in re.findall(r'\{(-?\d+),(-?\d+)\}',line)]
                require(cp==(atlas.seed if name=='replay20m' else pts), name+' seed')
            if name=='replay':
                rows=re.findall(r'"([.#]{14})"',src.read_text())
                require([(j-9,9-i) for i,row in enumerate(rows) for j,a in enumerate(row)
                         if a=='#']==pts,"replay grid")
            subprocess.run(['c++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
            if name=='replay':
                subprocess.run([str(exe)],input=(folder/'pair.csv').read_bytes(),check=True)
            elif name=='replay20m':
                subprocess.run([str(exe)],check=True)
            else:
                expected=(folder/(name+'.csv')).read_bytes()
                require(subprocess.check_output([str(exe)]).splitlines()==expected.splitlines(),
                        name+' data')
            print('PASS ',name,flush=True)
    with (folder/'subsets.csv').open() as f:
        rows=[tuple(map(int,r)) for r in csv.reader(f)]
    require([r[0] for r in rows]==list(range(8191)), 'missing subset')
    require(Counter((x,y) for m,t,x,y in rows)=={(2,2):1134,(2,-2):3790,
                (-2,2):1596,(-2,-2):1671} and max(r[1] for r in rows)+104==95576,
            'subset summary')
    with (folder/'pair.csv').open() as f:
        rows=list(csv.DictReader(f))
    require(Counter(r['kind'] for r in rows)==dict(S=68868,F=1638,B=77,T=1),
            'family totals')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean',help='Lean executable, default lean on PATH')
    ap.add_argument('--suite',choices=['main','python','all'],default='main',
                    help='python skips Lean, all includes the C++17 programs')
    args=ap.parse_args()
    integrity()
    compare()
    if args.suite!='python':
        formal(args.lean)
    check13.verify()
    if args.suite=='all':
        extra()
    print('PASS  '+args.suite)

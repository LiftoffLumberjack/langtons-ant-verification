#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the three standalone proofs and their underlying chart data."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import atlas
import check14

HERE=Path(__file__).resolve().parent

def check(ok, msg):
    if not ok:
        raise ValueError(msg)

def integrity():
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        check(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==digest,name)
    print("PASS  File digests",flush=True)

def compare(rebuild):
    html=(HERE/'Fourteen-Squares.html').read_text()
    tables=json.loads(re.search(r'^const raw=(.*);$',html,re.M)[1])
    marks=json.loads(re.search(r'^const seeds=(.*);$',html,re.M)[1])
    for i,(label,k,start) in enumerate(zip('ABC',[2,0,1],check14.THIRD+check14.STARTS)):
        src=(HERE/('Fourteen'+label+'.lean')).read_text()
        pts=ast.literal_eval(re.search(r'^def marks : List Pt := (.*)$',src,re.M)[1])
        check(len(pts)==len(set(pts))==14 and set(pts)==start[1]==set(atlas.seeds[k])==set(map(tuple,marks[i])),"marks "+label)
        data=re.findall(r'^   "([-0-9,:]+)"',src,re.M)
        check(len(data)==449 and ';'.join(data)==tables[i],"data "+label)
        if rebuild:
            cap,rows,maximum,origin=atlas.make(pts)
            check(cap==7 and rows==data and maximum==(12 if i==0 else 14) and origin==8,"chart "+label)
        print("PASS  Board",label,"matches across files",flush=True)

    src=(HERE/'Thirteen.lean').read_text()
    pts=ast.literal_eval(re.search(r'^def marks : List Pt := (.*)$',src,re.M)[1])
    check(pts==atlas.seeds[2][:-1],"13 marks")
    if rebuild:
        data=re.findall(r'^   "([-0-9,:]+)"',src,re.M)
        check(atlas.make(pts)[1]==data,"chart for 13")
    print("PASS  Thirteen matches Board A with its last mark removed",flush=True)

def formal(lean):
    version=subprocess.check_output([lean,"--version"],text=True)
    print(version.strip(),flush=True)
    check("version 4.19.0," in version,"expected Lean 4.19.0")
    for tag in ['A','B','C','Thirteen']:
        filename=('Fourteen'+tag if len(tag)==1 else tag)+'.lean'
        result=subprocess.check_output([lean,filename],cwd=HERE,text=True)
        check(result.strip()==(HERE/(tag+'.log')).read_text().strip(),"unexpected dependency log "+tag)
        print("PASS  Lean board "+tag,flush=True)

def extra():
    with TemporaryDirectory() as tmp:
        csv=(HERE/'exclusions/pair.csv').read_bytes()
        for name in ("pair","replay"):
            exe=Path(tmp)/name
            src=HERE/'exclusions'/(name+'.cpp')
            subprocess.run(['c++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
            if name=="pair":
                check(subprocess.check_output([str(exe)]).splitlines()==csv.splitlines(),"pair.csv")
            else:
                subprocess.run([str(exe)],input=csv,check=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lean',default='lean',help='Lean executable, default lean on PATH')
    ap.add_argument('--suite',choices=['main','python','all'],default='main',
                    help='python skips Lean, all also reruns the separate C++ exclusion study')
    args=ap.parse_args()
    integrity()
    compare(True)
    if args.suite!='python':
        formal(args.lean)
    subprocess.run([sys.executable,'check14.py'],cwd=HERE,check=True)
    if args.suite=='all':
        extra()
    print('PASS  '+args.suite)

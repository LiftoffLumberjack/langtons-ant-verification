"""Validate the list of deferred outer cuts and recheck shifted instances."""
from pathlib import Path
import re,subprocess,sys
rows=[]
farrows=[]
for l in Path('defer.log').read_text().splitlines():
    if not l.startswith("cut failure "):
        raise ValueError(l)
    v=list(map(int,re.findall(r'-?\d+',l)))
    if len(v)!=31 or v[1] not in (0,1) or v[0]!=-v[-2]-v[-1]:
        raise ValueError(l)
    if v[1]:farrows.append(l)
    rows.append(' '.join(map(str, v[:2]+v[3:5]+v[-4:])))
s=Path('Beyond.txt').read_text()
if not re.search(r'^deferred='+str(len(rows))+'$',s,re.M) or 'AUDIT t=12103 first=22 ' not in s:
    raise ValueError("incomplete base check")
order=Path('Order.txt').read_text()
if Path('order.log').read_text().splitlines()!=farrows or 'AUDIT t=12103 first=22 second=484 families=484 ' not in order:
    raise ValueError("mismatched family checks")
p=subprocess.run(['./QuickRepair'],input='\n'.join(rows)+'\n',text=True,capture_output=True)
print(p.stdout,end='')
if p.returncode or not p.stdout.startswith('PASS listed='+str(len(rows))+' '):
    raise ValueError(p.stderr)

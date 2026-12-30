"""Access to the pinned one-square certificate. Python 3.9+, standard library."""
import csv
import io
from pathlib import Path
import sys
from itertools import combinations
from collections import Counter, defaultdict
if not __debug__:
    raise SystemExit('Proof checks require assertions. Remove -O.')
ROOT=Path(__file__).resolve().parent
BASE=ROOT/'One-Black-Reunions'
sys.path.insert(0,str(BASE))
from classify import DATA, POINTS, SIG, RATE, RAYS, signature, pose, locate, onset, frequency

def table():
    with open(BASE/'positive.csv') as f:
        yield from csv.DictReader(f)

def save(out,name,data):
    if out:
        (ROOT/name).write_text(data,encoding='utf-8')
    assert (ROOT/name).read_text(encoding='utf-8')==data, name

def write(out,name,head,rows):
    s=io.StringIO()
    w=csv.writer(s,lineterminator='\n')
    w.writerow(head.split())
    w.writerows(rows)
    save(out,name,s.getvalue())

def cell(n):
    return int(DATA[n]['x']),int(DATA[n]['y'])

def labelkey(n):
    if n=='U':
        return (2,0)
    return (int(n.startswith('R')),int(n[1:]))

def fmt(xs):
    return ' '.join(str(x) for x in xs)

def shell(m):
    return [i for i in range(104) if m & (1<<i)]

def mask(s,t):
    assert s[:2]==t[:2]
    return sum(1<<i for i in range(104) if pose(s,i)==pose(t,i))

def pop(m):
    return bin(m).count('1')

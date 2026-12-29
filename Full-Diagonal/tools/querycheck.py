"""Cross-check the command-line implementations and the original finite surveys."""
from classify import *
import subprocess, os

if not __debug__:
    raise RuntimeError("Use Python without -O.")
assert len(odd_table)==353 and len(even_table)==167
for x, expected in {**odd_table,**even_table}.items():
    assert classify(x)==expected, (x, expected, classify(x))

values = list(range(-600,601))
values += [sign*10**100+i for sign in (-1,1) for i in range(8)]
args = [os.environ.get('LEAN','lean'),'-j2','-s','65536','--run',
        str(HERE.parent/'Lean/Query.lean'),'--',*map(str,values)]
observed=subprocess.check_output(args,text=True).splitlines()
assert observed[0]=="x,outcome,onset,dx,dy"
assert len(observed)==1+len(values)
for x, outcome in zip(values, observed[1:]):
    assert outcome == line(x), (x, outcome, line(x))
print('PASS. All 353 odd and 167 even survey entries agree.')
print('PASS. The Python and Lean programs agree for all 1,201 integers from -600 to 600.')
print('PASS. They also agree on all eight residue classes near both signs of 10^100.')
print('The general proof is in Lean. This comparison covers only the listed inputs.')

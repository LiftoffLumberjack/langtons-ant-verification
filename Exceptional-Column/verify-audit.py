"""Check the names and reported axiom sets in a fresh ColumnAudit log."""
from pathlib import Path
import sys,re
root=Path(__file__).resolve().parent
log=Path(sys.argv[1]) if len(sys.argv)>1 else root/'logs/audit.log'
expected=re.findall(r'^#print axioms (\S+)', (root/'Lean/ColumnAudit.lean').read_text(), re.M)
t=log.read_text()
entries=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", t)
deps={n:set(v.strip() for v in a.split(',') if v.strip()) for n,a in entries}
if len(expected)!=107 or len(entries)!=len(expected) or set(expected)!=set(deps):
    raise ValueError((len(entries),set(expected)-set(deps),set(deps)-set(expected)))
allowed={'Lean.ofReduceBool','Classical.choice','propext','Quot.sound'}
seen=set().union(*deps.values())
if not seen<=allowed or 'sorryAx' in t or 'error:' in t:
    raise ValueError(('Unexpected dependencies or error',seen-allowed))
print(len(entries),'declarations checked. Axioms in the union of the reports:',', '.join(sorted(seen)))
print('Earlier.Column.explicit_column:', ', '.join(sorted(deps['Earlier.Column.explicit_column'])))

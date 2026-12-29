"""Generate visit templates from the already certified baseline."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'baseline'))
from joins import table,edge
print(edge)
for (r,s),ts in sorted(table.items()):
 for t in ts:print(r,s,*map(int,t[:-1]))

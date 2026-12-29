"""Convert candidate route charts to Lean arrays checked by the verifier."""
from pathlib import Path
import sys
p=Path(sys.argv[1])
for r in map(int,sys.argv[2:] or ['1','2','3','4','5']):
 def lines(k):return (p/(k+str(r))).read_text().splitlines()
 a,s,c,l,u,t,g,x,y,i,j,d=map(int,lines('S')[0].split(','))
 mask=','.join('('+v+')' for v in lines('H'))
 branch=['neA','neB','swA','swB','swA'][r-1]
 rows=lines('R')
 body=',\n'.join('  "'+';'.join(rows[k:k+256])+'"' for k in range(0,len(rows),256))
 Path(f'OddPath{r}.lean').write_text(f'''import OddRoute
import OddExit
namespace Earlier.OddPatch.P{r}
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def D : Route := ⟨⟨{s},{c},{l},{u}⟩,.{branch},⟨{a},{s//4},0⟩,⟨{t},{g},0⟩,
  ⟨{x},{i},0⟩,⟨{y},{j},0⟩,Patch.dirOf {d},[{mask}]⟩
def rows : Patch.Rows := Patch.parse (String.intercalate ";" [
{body}])
theorem pass : verifyRoute D rows = true := by native_decide
theorem highway : exitOK D.branch D.heading D.mask = true := by native_decide
end Earlier.OddPatch.P{r}
''')

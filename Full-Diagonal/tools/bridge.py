"""Fill the finite ranges before all chart parameters are large enough."""
import csv
from pathlib import Path
with Path(__file__).with_name("scan.csv").open() as f:
    rows={int(r['x']):r for r in csv.DictReader(f)}
print('''import OddMiddle
/- First members of each progression before the symbolic charts apply. -/
namespace Earlier.OddSetup
set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def limit : Branch → Nat
 | .neA | .neB | .swB => 3
 | .swA => 46

def bridgeRows : Branch → List (Nat × Pt)''')
for b,x,dx,N in [('neA',175,4,3),('neB',177,4,3),('swA',-255,-4,46),('swB',-257,-4,3)]:
    print(f' | .{b} => [')
    vals=[]
    for h in range(N):
        r=rows[x+h*dx]
        t,u,v=map(int,(r['ray_time'],r['dx'],r['dy']))
        vals.append(f'    ({t},{u},{v})')
    print(',\n'.join(vals)+']')
print('''
def bridgeCheck (b : Branch) :=
 (List.range (limit b)).all fun m =>
  checkRow (xAt b m) ((bridgeRows b)[m]?.getD (0,0,0))

theorem bridge_verified (b : Branch) : bridgeCheck b = true := by
 cases b <;> native_decide

theorem bridge (b : Branch) (m : Nat) (hm : m < limit b) :
    Escapes (xAt b m) := by
 have proof := List.all_eq_true.mp (bridge_verified b) m (List.mem_range.mpr hm)
 unfold checkRow at proof
 exact ⟨_, Sprint.escape proof⟩

end Earlier.OddSetup
#check Earlier.OddSetup.bridge
#print axioms Earlier.OddSetup.bridge''')

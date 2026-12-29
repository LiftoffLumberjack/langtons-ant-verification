"""Write the candidate table to standard output. No trajectory claims here."""
import csv
from pathlib import Path
with Path(__file__).with_name('scan.csv').open() as f:
    table = [r for r in csv.DictReader(f) if -253 <= int(r['x']) <= 173]
if [int(r['x']) for r in table] != list(range(-253,174,2)):
    raise ValueError("Need exactly the odd anchors from -253 to 173 in order")
print('''import OddMiddle
/- Proposed witnesses. The correctness theorem takes success as an explicit hypothesis. -/
namespace Earlier.OddSetup
set_option maxRecDepth 12000
def candidates : List (Nat × Pt) := [''')
rows = []
for r in table:
    t,dx,dy = map(int,(r['ray_time'],r['dx'],r['dy']))
    if min(t,abs(dx),abs(dy))<=0 or abs(dx)!=2 or abs(dy)!=2:
        raise ValueError(r)
    rows.append(f"  ({t}, {dx}, {dy})")
print(',\n'.join(rows)+']')
print('''
theorem candidate_count : candidates.length = 214 := by decide

theorem prepared_middle (ok : middlePass candidates = true) :
    ∀ i : Nat, i < 214 → Escapes (-253+2*(i:Int)) := middle_of_pass ok

end Earlier.OddSetup
#check Earlier.OddSetup.prepared_middle
#print axioms Earlier.OddSetup.prepared_middle''')

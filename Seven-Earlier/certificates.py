from tab import ns,tables
from pathlib import Path
for n in ns:
 t=tables(n)
 rows=[]
 for key,vs in t.items():
  row=[','.join(map(str,key))]
  for events in vs:
   row.append(','.join(str(a) for e in events for a in e))
  rows.append(':'.join(row))
 body=',\n'.join('  "'+';'.join(rows[i:i+32])+'"' for i in range(0,len(rows),32))
 f='Case'+str(-n)
 Path(f+'.lean').write_text('''import Seven
namespace Earlier.'''+f+'''
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def atlas : Atlas := parseAtlas (String.intercalate ";" [
'''+body+'''])
theorem checked : verify ('''+str(n)+''') atlas = true := by native_decide
theorem result : Covers ('''+str(n)+''') := sound (by decide) checked
end Earlier.'''+f+'\n')

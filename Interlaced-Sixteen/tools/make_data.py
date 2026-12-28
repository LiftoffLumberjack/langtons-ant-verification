from pathlib import Path
import sys
tag=sys.argv[1]
assert tag in ('Even','Odd')
f=open('Data'+tag+'.lean','w')
print('import Atlas\nnamespace Ant.'+tag+'\nset_option maxRecDepth 20000\nset_option maxHeartbeats 10000000',file=f)
for name,file,sep in [('tileData','tiles',';'),('keyData','keys',';')]:
 data=Path(file).read_text().splitlines()
 print('def '+name+' : String := String.intercalate ";" [', file=f)
 print(',\n'.join('  "'+sep.join(data[i:i+40])+'"' for i in range(0,len(data),40))+']',file=f)
print('def atlas : Atlas := parseAtlas tileData keyData\nend Ant.'+tag,file=f)

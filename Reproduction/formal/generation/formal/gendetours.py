# SPDX-License-Identifier: MIT
import sys
sys.path.insert(0,'../kit')
from detours import CASES
from lookup import events, c
with open('Alternatives.lean','w') as f:
    print('import DetourCheck\nnamespace Ant\n',file=f)
    for i,(x,y,sx,sy,_,_,old,new) in enumerate(CASES):
        B,h,b=events(x,y)[0]
        A=events(x+4*sx,y+4*sy)[0][0]-256-B
        def path(seed,l):
            P=c.simulate(seed,(0,0,0),B+l+1)[0][B:]
            return 'parsePath "'+';'.join(f'{u-x},{v-y},{d},{b}' for u,v,d,b in P)+'"'
        print(i,x,y,4*sx,4*sy,A,B,old,new)
        print(f'def alt{i} : Detour := ⟨⟨({x},{y}),({2*sx},{2*sy}),.{"nesw"[h]}, {A}, {B}, '+path(c.SEED|{(x,y)},new)+f'⟩,{old},{new},'+path(c.SEED,old)+'⟩',file=f)
    print('def alternatives := [alt0,alt1,alt2,alt3,alt4,alt5,alt6,alt7]\nend Ant',file=f)

# SPDX-License-Identifier: MIT
import sys
sys.path.insert(0,'../kit')
from lookup import events, c
extras=[(-2,-3,301,305),(7,1,143,159),(-2,5,143,159),(5,-10,143,159),(-8,-2,31,43),(-7,-2,49,21),(-8,-8,143,159)]
with open('MoreData.lean','w') as f:
    print('import Consequences\nnamespace Ant\n',file=f)
    for i,(x,y,old,new) in enumerate(extras):
        B,h,b=events(x,y)[0]
        def path(seed,l):
            P=c.simulate(seed,(0,0,0),B+l+1)[0][B:]
            return 'parsePath "'+';'.join(f'{u-x},{v-y},{d},{b}' for u,v,d,b in P)+'"'
        print(f'def single{i} : Detour := ⟨⟨({x},{y}),(0,0),.{"nesw"[h]}, 0, {B}, '+path(c.SEED|{(x,y)},new)+f'⟩,{old},{new},'+path(c.SEED,old)+'⟩',file=f)
    print('def singles := [single0,single1,single2,single3,single4,single5,single6]\nend Ant',file=f)

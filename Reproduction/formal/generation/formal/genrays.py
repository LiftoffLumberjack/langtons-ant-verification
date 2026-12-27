# SPDX-License-Identifier: MIT
import sys
sys.path.insert(0,'../kit')
import check as c
with open('Rays.lean','w') as f:
 print('import RayCheck\nnamespace Ant\n',file=f)
 for nm,x0,y0,h,bl,A,B in c.DIRECTIONS:
    x,y=c.rotate(2,2,h)
    P=c.simulate(c.SEED|{(x0,y0)},(0,0,0),B+278)[0][B:]
    print('def '+nm+' : Ray := ⟨('+str(x0)+','+str(y0)+'),('+str(x)+','+str(y)+'),.'+'nesw'[h]+', '+str(A)+', '+str(B)+', parsePath "'+';'.join(f'{u-x0},{v-y0},{d},{b}' for u,v,d,b in P)+'"⟩',file=f)
 print('end Ant',file=f)

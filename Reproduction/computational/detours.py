#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verify eight full-coverage alternatives; see the manuscript and README.
The first-contact key is (n,block,1,0,offset). Both compared segments
lie within the fixed turn word. Coordinates increase by (4*sx,4*sy).
"""
from collections import Counter
from lookup import prefix
import check as c
CASES=[
 (11,5, 1,1, 0,28,143,159),
 (-6,9, -1,1, 1,28,143,159),
 (-12,-12, -1,-1, 9,28,143,159),
 (9,-14, 1,-1, 5,28,143,159),
 (-12,-2, -1,0, 8,28,31,43),
 (-11,-2, -1,0, 8,33,49,21),
 (-1,-14, 0,-1, 4,28,31,43),
 (-1,-13, 0,-1, 4,33,49,21)]
def test():
    for x0,y0,sx,sy,i,m,old,new in CASES:
        records=[]
        # Stabilization proof as for the four escaping rays. All coarse
        # intercepts are at most 8. The mark belongs to a fixed word.
        for n in range(42):
            mark=x0+4*n*sx,y0+4*n*sy
            key=n,i,1,0,m
            event,h,r=c.visits(*mark)[0]
            assert mark not in prefix and event==key and r==0
            word=c.FIX[c.PLAN[i][2]][m:m+old]
            assert len(word)==old
            path,end=c.draw((0,0,h),word)
            def info(a,b):
                assert abs(a)<=16 and abs(b)<=16
                z=mark[0]+a,mark[1]+b
                assert max(abs(z[0]//4-sx*n),abs(z[1]//4-sy*n))<=8
                pre=len(prefix.get(z,[]))
                keys=[t for t,g,q in c.visits(*z)]
                before=pre+sum(t<key for t in keys)
                later=sum(t>=(n,i,1,0,m+old) for t in keys)
                return before,later,int((z in c.SEED)^(before%2))
            # Run the marked alternative directly with lazily queried bits.
            pos=(0,0,h)
            alt=[]
            flips=Counter({(0,0):1})
            for j in range(new):
                u,v,g=pos
                bit=info(u,v)[2]^(flips[u,v]%2)
                alt.append((*pos,bit))
                flips[u,v]+=1
                pos=c.move(u,v,g,bit)
            assert pos==end
            orig=Counter(z[:2] for z in path)
            changed=Counter(z[:2] for z in alt)
            for z in set(orig)|set(changed):
                pre,post,bit=info(*z)
                assert pre+changed[z]+post>=1
                assert not ((flips[z]+orig[z])%2 and post)
            records.append((path,alt))
        assert all(p==records[0] for p in records)
        print('Mark',(x0,y0),'increment',(4*sx,4*sy),'replaces',old,'reads by',new,'net',new-old)
    print('All eight families preserve full coverage.')
if __name__=='__main__': test()

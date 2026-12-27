#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check all alternatives not certified as highways in the C++ survey."""
import csv
from collections import Counter
import check as c
from lookup import events

def classify(path='survey.csv',radius=50):
    with open(path,newline='') as f:
        table=list(csv.DictReader(f))
    cells={(x,y) for x in range(-radius,radius+1) for y in range(-radius,radius+1)}-c.SEED
    assert len(table)==len(cells)
    assert {(int(z['x']),int(z['y'])) for z in table}==cells
    assert all(z['exit'] in ('?','NE','NW','SE','SW') for z in table)
    shifts=Counter()
    rows=['x,y,old_duration,new_duration']
    for z in table:
        a=int(z['x']),int(z['y'])
        t=int(z['first_read'])
        assert events(*a)[0][0]==t
        if z['exit']!='?':continue
        # Simulate from time zero on each board. The two finite pieces
        # must have a common endpoint and heading, and every changed
        # cell must lie outside the original tail.
        _,board,pose=c.simulate(c.SEED,(0,0,0),t)
        assert pose[:2]==a and a not in board
        for old,new in ((143,159),(31,43),(49,21),(301,305)):
            base,b1,p1=c.simulate(board,pose,old)
            alt,b2,p2=c.simulate(board|{a},pose,new)
            if p1!=p2:continue
            delta=b1^b2
            if any(events(*q)[-1][0]>=t+old for q in delta):continue
            # Only sites lost from the replaced segment need checking.
            lost={u[:2] for u in base}-{u[:2] for u in alt}
            assert all(any(i<t or i>=t+old for i,h,r in events(*q)) for q in lost)
            rows.append(','.join(map(str,(*a,old,new))))
            shifts[new-old]+=1
            break
        else: raise AssertionError((a,t))
    print('Extra marks tested:',len(cells))
    print('Escapes by direction:',dict(sorted(Counter(z['exit'] for z in table if z['exit']!='?').items())))
    print('Complete coverage after detour:',sum(shifts.values()))
    print('Detours grouped by added time:',dict(sorted(shifts.items())))
    assert radius!=50 or shifts==Counter({16:45,12:21,-28:21,4:1})
    with open('detour-times.csv','w') as f: f.write('\n'.join(rows)+'\n')
    print('PASS')
if __name__=='__main__':
    classify()

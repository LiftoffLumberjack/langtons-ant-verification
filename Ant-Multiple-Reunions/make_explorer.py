"""Create the standalone interactive page from checked records and independent traces."""
from common import *
from ray_certificate import walk
from group import group
import json

Q=[(4,8),(9,-7),(16,-2),(17,-11)]
def pack(cells,category,number):
    result=group(cells)
    assert result['every_pair_recurs']
    start=result['latest_onset']
    S=[signature(*locate(*z)) for z in cells]
    block=[[pose(s,t) for s in S] for t in range(start,start+104)]
    joint=[start+j for j,r in enumerate(block) if len(set(r))==1]
    assert result['repeating_times']==joint
    data=dict(c=cells,a=start,f=len(joint),p=result['distinct_paths'],v=result['drift'],
              b=block,tag=category,id=number)
    if cells==Q:
        w=[walk(z,start+104) for z in cells]
        def at(t):
            return [(r[t][0],r[t][1],'NESW'[r[t][2]]) for r in w]
        assert all(at(start+i)==r for i,r in enumerate(block))
        data['early']={str(t):at(t) for t in (524,525,590,1863)}
    return data

def run():
    data=[pack(Q,'Quartet',0)]
    with open(ROOT/'triples.csv') as src:
        rows=list(csv.DictReader(src))
    for i,r in sorted(enumerate(rows,1),key=lambda ir:(-int(ir[1]['F']),ir[0])):
        g=pack([cell(r[j]) for j in 'ABC'],'Triple',i)
        assert g['f']==int(r['F'])
        data.append(g)
    with open(ROOT/'tails.csv') as src:
        for r in csv.DictReader(src):
            if tuple(int(r[t]) for t in ('distinct_tails','distinct_paths','F')) in ((3,2,5),(6,2,1),(11,2,0)):
                data.append(pack([cell(a) for a in r['witness_labels'].split()],'Shared routes',0))
    assert len(data)==59
    html=(ROOT/'explorer.template').read_text(encoding='utf-8')
    assert html.count('__RECORDS__')==1
    (ROOT/'Ant-Multiple-Reunions.html').write_text(html.replace('__RECORDS__',json.dumps(data,separators=(',',':'))),encoding='utf-8')
if __name__=='__main__':
    run()

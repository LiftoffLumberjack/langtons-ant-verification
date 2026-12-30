"""Cross-check frequency geometry and derive the synchronization classes."""
from collections import defaultdict, Counter
from pathlib import Path
from itertools import combinations
import csv
from classify import (DATA, POINTS, RAYS, RATE, SIG, WORDS, HITS, ROOT, classify,
                      frequency, pose, signature, locate)
from ray_certificate import walk


def check():
    # Directly vary the relative time of the two clocks, independently
    # of the formula solving for a winding number in classify.geometry.
    lean = (ROOT/'Lean'/'Geometry.lean').read_text()
    for d,table in HITS.items():
        label = ('n' if d[1]>0 else 's') + ('e' if d[0]>0 else 'w')
        assert ('| .'+label+' => "'+WORDS[d]+'"') in lean
        alt = Counter()
        for g in range(-446,447):
            for i in range(104):
                x,y,h=pose((*d,0,0,0),i)
                a,b,j=pose((*d,0,0,g),i)
                if h==j and abs(x-a)<=1:
                    alt[x-a,y-b,g]+=1
        assert table==alt
    print('All four Lean words and 4 x 1,169 displacement multiplicities agree.')
    with open(ROOT/'positive.csv') as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==37868
    assert Counter((r['same_path'],r['kind']) for r in rows)=={
        ('0','point'):877,('0','product'):10,('0','diagonal'):4,
        ('1','point'):35774,('1','product'):1200,('1','diagonal'):3}
    assert {int(r['F']) for r in rows if r['kind']!='point'}==set(range(1,10))|{14,104}
    assert Counter(int(r['F']) for r in rows if r['same_path']=='0' and int(r['F'])>=5)==dict(
        enumerate([53,25,12,14,7,7,12,4,5,1,5,7,7],5))
    assert {int(r['F']) for r in rows if r['same_path']=='0' and r['kind']!='point'
            and 'U' not in [r['left'],r['right']]}=={1,2,4}
    assert {int(r['F']) for r in rows if all(r[k].startswith('P') and int(r[k][1:])<1376
            for k in ('left','right'))}==set(range(1,18))|{104}
    assert any(frequency(SIG['P0'],SIG['P'+str(i)])==0 for i in range(1,1376))
    print('Checked the spectrum and its realization within the first 1,376 cells.')
    constants=['U']+[z for z in RAYS if RATE[z]==(0,0)]
    groups=defaultdict(list)
    for z in POINTS.values():
        groups[SIG[z]].append(z)
    inf={z:len(groups.pop(SIG[z])) for z in constants}
    assert inf==dict(U=9,R13=35,R14=17,R27=16,R28=5,R60=10,R61=5,R70=14,R75=11,R89=22)
    print('Extra prefix members of infinite synchronized classes',inf)
    sync=[(r['kind'],r['left'],int(r['i']),r['right'],int(r['j'])) for r in rows
          if r['F']=='104' and any(r[z] in RAYS and any(RATE[r[z]]) for z in ('left','right'))]
    assert sync==[('diagonal','R46',1,'R57',0),('point','R46',0,'P1807',0)]
    assert groups[SIG['R46']]==['P1807']
    groups[SIG['R46']].append('R46[0]')
    sizes=Counter(map(len,groups.values()))
    assert sizes=={1:1403,2:48,3:11,4:6,5:4,7:2,8:2,12:2,21:1,22:1}
    print('Finite class sizes before adding the infinite sequences of singles and doubles',dict(sorted(sizes.items())))
    assert classify(3,1,2,4)['repeating_times']==[629,*range(643,651),*range(675,683)]
    a,b=(1,-5),(3,-6)
    z=classify(*a,*b)
    assert z['eventual_count']==104 and z['common_highway_time']==5332
    p,q=walk(a,5332),walk(b,5332)
    assert p[3152]!=q[3152] and p[3153]==(3,-4,3) and p[3153:]==q[3153:]
    assert all(int(DATA[z[side][0]]['contact'])<3153 for side in ('first','second'))
    print('Two touched starts synchronize permanently at time 3,153. The 17-match example agrees.')


if __name__=='__main__':
    check()

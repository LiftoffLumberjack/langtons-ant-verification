"""Reconcile different case splits using completed logs. No ant search is executed here."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'fresh'))
from verify import coverage
if not __debug__:raise RuntimeError("Run with assertions")
def receipt(name,step,west=False):
    suffix='-west' if west else ''
    r=(root/'fresh'/f'{name}-{step}{suffix}.log').read_text().splitlines()
    assert r[0].split()[:3]==['board',name,str(step)]
    if not west:coverage(r)
    total=r[-1].split()
    assert total[0]==('WEST-ONLY' if west else 'PASS') and int(total[1])==len(r)-3
    count=[0,0,0]
    decisions=denied=depth=trials=0
    for job in r[2:-1]:
        box,info,tail=job.split('|')
        region=int(box.split()[1])
        if west:assert region==1
        trials+=int(info.split()[-1])
        p,d,x,m=map(int,tail.split())
        count[region]+=p
        decisions+=d
        denied+=x
        depth=max(depth,m)
    assert list(map(int,total[2:]))==[sum(count),decisions,denied,depth]
    return count,len(r)-3,decisions,denied,depth,trials
totals=[0]*7
for name,step,dirs in [('9f',0,['nine']),('9f',28,['first']),('9g',0,['nine']),('9g',28,['firstG','southG'])]:
    old=[0,0,0]
    n=depth=0
    for folder in dirs:
        rows=(root/'previous'/folder/(name+'.log')).read_text().splitlines()
        for row in rows:
            v=row.split()
            assert v[0]==name and v[-1]=='PASS' and v[-5]=='checks'
            n+=1
            old[2 if folder=='southG' else int(v[2])]+=int(v[-4])
            depth=max(depth,int(v[-2]))
    now,k,d,x,m,trials=receipt(name,step)
    assert old[0]==now[0] and old[2]==now[2]==0 and depth==m
    calibrated=now[:]
    if name=='9g':calibrated[1]=receipt(name,step,True)[0][1]
    assert calibrated==old
    print(name,step,'old',old,'new',now,'adjusted',calibrated,'max depth',m)
    totals=[a+b for a,b in zip(totals,[n,sum(old),k,sum(now),d,x,trials])]
assert totals==[752,1929381449,701,1929038033,11979970,8814547,91517]
print('PASS jobs, probes, new jobs, new probes, decisions, rejected choices, direct evaluations',*totals)

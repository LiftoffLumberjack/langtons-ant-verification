"""Classify any finite set of one-square starts, with unbounded integer coordinates."""
from common import *
from classify import classify

def group(points):
    if len(points)<2 or len(set(points))!=len(points):
        raise ValueError('Enter at least two distinct coordinate pairs.')
    labeled=[locate(*x) for x in points]
    records=[signature(*v) for v in labeled]
    start=max(onset(*v) for v in labeled)
    paths=len({s[:4] for s in records})
    tails=len(set(records))
    edges=[]
    for i,j in combinations(range(len(points)),2):
        s,t=records[i],records[j]
        f=frequency(s,t)
        same=s[:4]==t[:4]
        edges.append((i+1,j+1,f,s[-1]-t[-1] if same else None))
    result={'distinct_paths':paths,'distinct_synchronized_tails':tails,
            'nonmerging':paths==len(points),'every_pair_recurs':all(e[2] for e in edges),
            'pair_table_I_J_F_lag':edges,'latest_onset':start}
    if all(t[:2]==records[0][:2] for t in records):
        times=[t for t in range(start,start+104) if len({pose(x,t) for x in records})==1]
        result.update(joint_frequency=len(times),repeating_times=times,drift=records[0][:2])
    else:
        # One mixed-drift pair bounds the entire set of post-onset candidates.
        j=next(j for j,t in enumerate(records) if t[:2]!=records[0][:2])
        candidates=classify(*points[0],*points[j])['isolated_times_after_both_onsets']
        times=[t for t in candidates if t>=start and len({pose(x,t) for x in records})==1]
        result.update(joint_frequency=0,isolated_joint_times_after_latest_onset=times)
    return result

def test():
    q=group([(4,8),(9,-7),(16,-2),(17,-11)])
    assert q['every_pair_recurs'] and q['nonmerging'] and q['joint_frequency']==0
    assert group([(-7,18),(-8,1),(1,1)])['repeating_times']==[9802,9803]
    assert group([(0,0),(1,0),(3,5)])['joint_frequency']==0
    z=10**80
    assert group([(100,100),(-57,-31),(-57-2*z,-31-2*z)])['distinct_synchronized_tails']==2
    assert group([(100,100),(101,100),(102,100)])['joint_frequency']==104
    assert group([(-58-2*z,-35-2*z),(-57-2*z,-33-2*z)])['joint_frequency']==104
    for r in csv.DictReader(open(ROOT/'tails.csv')):
        o=group([cell(x) for x in r['witness_labels'].split()])
        assert o['every_pair_recurs']
        assert o['distinct_synchronized_tails']==int(r['distinct_tails'])
        assert o['distinct_paths']==int(r['distinct_paths'])
        assert o['joint_frequency']==int(r['F'])
        assert sorted(t%104 for t in o['repeating_times'])==list(map(int,r['witness_residues'].split()))
    print('Classifier OK on all tail-table examples, mixed drifts, unread squares and very deep rays.')

if __name__=='__main__':
    args=list(map(int,sys.argv[1:]))
    if len(args)%2 or len(args)<4:
        raise SystemExit('Example: python3 -B group.py 4 8 9 -7 16 -2 17 -11')
    for k,v in group(list(zip(args[::2],args[1::2]))).items():
        print(k,v)

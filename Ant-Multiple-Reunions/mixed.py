"""All groups, including mergers and repeated synchronized trajectories."""
from common import *
from math import comb

def core_graph():
    # Each member of S is a full synchronized tail. All 10 infinite
    # classes have prefix representatives. The only moving ray that
    # meets a prefix signature exactly is R46 at index zero.
    members=defaultdict(list)
    for a in POINTS.values():
        members[SIG[a]].append(a)
    S=set(members)
    inf={SIG[z]:z for z in ['U',*RAYS] if not any(RATE[z])}
    assert len(S)==1490 and len(inf)==10 and set(inf)<=S
    moving={z for z in RAYS if any(RATE[z])}
    sync=set()
    edges={}
    boundary=defaultdict(set)
    outside=set()
    def side(z):
        # R46[k+1] and R57[k] name the same tail. Keep R46 as representative.
        return 'R46' if z=='R57' else z
    def process(a,i,b,j,n):
        s,t=signature(a,i),signature(b,j)
        if s==t:
            assert n==104
            return
        assert n>0 and n!=104
        if s in S and t in S:
            key=tuple(sorted([s,t]))
            assert edges.setdefault(key,n)==n
        elif s in S:
            boundary[t].add(s)
        elif t in S:
            boundary[s].add(t)
        else:
            outside.add(tuple(sorted((side(a),side(b)))))
    for r in table():
        a,b=r['left'],r['right']
        i,j,n=map(int,(r['i'],r['j'],r['F']))
        if n==104 and (a in moving or b in moving):
            sync.add((r['kind'],a,i,b,j))
        process(a,i,b,j,n)
        if r['kind']=='diagonal':
            # Beyond the initial pair, neither endpoint is a core tail.
            assert a in moving and b in moving
            process(a,i+1,b,j+1,n)
    assert sync=={('point','R46',0,'P1807',0),('diagonal','R46',1,'R57',0)}
    assert outside=={('R46','R47'),('R55','R62')}
    assert len(boundary)==8 and sum(map(len,boundary.values()))==13
    external={signature('R47',i) for i in [0,1]}|{signature('R55',i) for i in range(1,7)}
    assert set(boundary)==external
    assert all(tuple(sorted((s,t))) not in edges for adj in boundary.values() for s,t in combinations(adj,2))
    # Rebuild the entire core graph separately by bucketing poses by
    # drift and absolute time residue. The shift per period then cancels.
    ids=sorted(S)
    seen=defaultdict(list)
    masks=defaultdict(int)
    for s in ids:
        for t in range(104):
            key=s[:2],t,pose(s,t)
            for r in seen[key]:
                masks[r,s]|=1<<t
            seen[key].append(s)
    assert {e:pop(m) for e,m in masks.items()}==edges
    assert len(edges)==3318
    caps={s:(0 if s in inf else len(a)+int(s==SIG['R46'])) for s,a in members.items()}
    return members,caps,inf,edges,masks,boundary

def visit(S,masks):
    # All cliques, no repetitions, using one bit set per joint time residue.
    after=defaultdict(set)
    for s,t in masks:
        after[s].add(t)
    def step(group,available,bits):
        for t in sorted(available):
            h=group+(t,)
            p=bits & masks[group[0],t]
            yield h,p
            yield from step(h,available & after[t],p)
    for s in sorted(S):
        yield from step((s,),after[s],(1<<104)-1)

def check(out=False):
    members,caps,inf,edges,masks,boundary=core_graph()
    ext={signature('R47',i):('R47',i) for i in [0,1]}
    ext.update({signature('R55',i):('R55',i) for i in range(1,7)})
    b_rows=[]
    for s,nb in sorted(boundary.items()):
        for t in sorted(nb):
            assert caps[t]>0
            b_rows.append([*ext[s],members[t][0],caps[t],1+int(s[:4]!=t[:4]),pop(mask(s,t))])
    write(out,'boundary.csv','ray i core_representative core_capacity paths F',b_rows)
    groups=Counter(); unbounded=Counter(); ex={}; totals=Counter()
    # Size profiles for core cliques. Zero denotes an infinite class.
    profiles=Counter()
    for g,m in visit(members,masks):
        k=len(g)
        f=pop(m)
        r=len({s[:4] for s in g})
        sizes=tuple(sorted(caps[s] for s in g))
        profiles[k,r,f,sizes]+=1
        if k<3:
            continue
        h=k,r,f
        totals[k]+=1
        groups[h]+=1
        if sizes[0]==0:
            unbounded[h]+=1
        if h not in ex:
            ex[h]=(g,m)
    assert dict(totals)=={3:13943,4:43874,5:82668,6:92130,7:61864,8:25523,9:6454,10:936,11:61}
    assert sum(totals.values())==327453
    assert sum(n for (k,r,f),n in groups.items() if k==6 and f)==11
    assert sum(n for (k,r,f),n in groups.items() if k>=7 and f)==0
    assert [max(f for k,r,f in groups if k==j) for j in range(3,12)]==[5,2,1,1,0,0,0,0,0]
    assert groups[3,3,0]==44 and groups[3,3,1]==7 and groups[3,3,2]==2
    assert groups[4,4,0]==1
    # A second count of all joint cliques via inclusion in one pose bucket.
    cells=defaultdict(int)
    for s in members:
        for t in range(104):
            cells[s[:2],t,pose(s,t)]+=1
    assert max(cells.values())==6
    for k in range(3,12):
        assert sum(comb(v,k) for v in cells.values() if v>=k)==sum(
            f*n for (j,r,f),n in groups.items() if j==k)
    # Store a witness with actual prefix labels for each outcome.
    data=[]
    for h,n in sorted(groups.items()):
        g,m=ex[h]
        data.append([*h,n,unbounded[h],fmt(members[x][0] for x in g),fmt(shell(m))])
    write(out,'tails.csv','distinct_tails distinct_paths F groups with_infinite_member witness_labels witness_residues',data)
    write(out,'profiles.csv','distinct_tails distinct_paths F capacities groups',
          ([k,r,f,fmt(c),n] for (k,r,f,c),n in sorted(profiles.items())))
    write(out,'core.csv','u v p B G capacity prefix_labels extra',
          ([*s,caps[s] or 'inf',fmt(members[s]),inf.get(s,'R46[0]' if s==SIG['R46'] else '')] for s in sorted(members)))
    print('Core has',len(members),'different synchronized tails and',len(edges),'edges.')
    print('No triangle of distinct tails extends beyond the core.')
    print('Counts for 3 through 11 distinct tails',sorted(totals.items()))
    print('Joint frequencies by size',[(k,sorted({f for j,r,f in groups if k==j})) for k in sorted(totals)])
    print('Maximal sizes for pairwise and simultaneous recurrence are 11 and 6.')
    print('Cliques with six distinct tails and joint recurrence',sum(n for (k,r,f),n in groups.items() if k==6 and f))

if __name__=='__main__':
    check(sys.argv[1:]==['--generate'])

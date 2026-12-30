"""Count actual unordered n-seed sets with every pair recurrent.
A blank frequency is not used. Zero means pairwise recurrence without a joint recurrence.
"""
import math
from common import *

def profiles():
    # The core table covers all k>=3 cliques and core-core edges.
    with open(ROOT/'profiles.csv') as f:
        for r in csv.DictReader(f):
            yield tuple(int(r[x]) for x in ('distinct_tails','distinct_paths','F')),tuple(map(int,r['capacities'].split())),int(r['groups'])
    # Remaining core-boundary edges, one per distinct pair of signatures.
    with open(ROOT/'boundary.csv') as f:
        for r in csv.DictReader(f):
            yield (2,int(r['paths']),int(r['F'])),(1,int(r['core_capacity'])),1
    # All wholly exterior edges in the quotient. Each line is infinite.
    for paths,frequency,capacity in [(1,2,2),(2,2,2),(2,1,1),(2,4,1)]:
        yield (2,paths,frequency),(1,capacity),math.inf

def ways(caps,n):
    # Choose a nonempty subset of each signature class. Return the
    # coefficient of X^n in the product of ((1+X)^m - 1).
    if len(caps)>n:
        return 0
    if 0 in caps:
        return math.inf
    if sum(caps)<n:
        return 0
    if n==len(caps):
        return math.prod(caps)
    d={0:1}
    for i,c in enumerate(caps):
        nd=Counter()
        for a,v in d.items():
            for b in range(1,min(c,n-a-(len(caps)-i-1))+1):
                nd[a+b]+=v*math.comb(c,b)
        d=nd
    return d.get(n,0)

def count(n):
    if n<2:
        raise ValueError('Choose at least two distinct starting squares.')
    result=Counter({(1,1,104):math.inf})
    for key,caps,mult in profiles():
        if result[key]==math.inf:
            continue
        coeff=ways(caps,n)
        if coeff:
            result[key]+=mult*coeff
    return result

def spectrum(out=False):
    mx=Counter();unlim=Counter()
    for (k,d,f),sizes,n in profiles():
        # For this type every n from k through capacity is attainable.
        cap=math.inf if 0 in sizes else sum(sizes)
        mx[k,d,f]=max(mx[k,d,f],cap)
        if math.isinf(cap) or math.isinf(n):
            unlim[k,d,f]=max(unlim[k,d,f],cap)
    mx[1,1,104]=unlim[1,1,104]=math.inf
    write(out,'limits.csv','tails paths F largest_size largest_with_infinitely_many_sets',
          ([*key,v,unlim[key]] for key,v in sorted(mx.items())))
    pair=count(2);tri=count(3);quad=count(4)
    assert [pair[2,2,f] for f in range(1,18)]==[math.inf]*4+[53,25,12,14,7,7,12,4,5,1,5,7,7]
    assert [tri[3,3,f] for f in (0,1,2)]==[46,7,2] and quad[4,4,0]==1
    assert max(k for k,d,f in mx)==11 and max(k for k,d,f in mx if f)==6
    assert max(d for k,d,f in mx)==4 and max(d for k,d,f in mx if f)==3
    print('Population profiles reproduce the independent counts for pairs, triples and the quartet.')
    print('Largest joint group sizes for F=1 through 17',
          [max(v for (k,d,j),v in mx.items() if j==f) for f in range(1,18)])
    print('Largest sizes for pairwise cliques using three or four distinct paths',
          [max(v for (k,r,f),v in mx.items() if r==d) for d in [3,4]])

if __name__=='__main__':
    if len(sys.argv)==2 and sys.argv[1].isdigit():
        print('tails paths joint_frequency unordered_sets')
        for key,n in sorted(count(int(sys.argv[1])).items()):
            print(*key,n)
    else:
        spectrum(sys.argv[1:]==['--generate'])

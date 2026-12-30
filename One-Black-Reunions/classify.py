"""Exact pair classifier, canonical records and exhaustive positive-pair census."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import csv
import io
import sys

if not __debug__:
    raise SystemExit('Run without -O to enable the proof checks.')
ROOT=Path(__file__).resolve().parent

with open(ROOT/'seeds.csv') as f:
    DATA={r['id']:r for r in csv.DictReader(f)}
with open(ROOT/'words.csv') as f:
    WORDS={(int(r['u']),int(r['v'])):r['W'] for r in csv.DictReader(f)}

POINTS={}; RAYS={}; SIG={}; RATE={}
for name,r in DATA.items():
    SIG[name]=tuple(int(r[k]) for k in ('u','v','p','B','G'))
    RATE[name]=int(r['dB']),int(r['dG'])
    if name=='U':
        continue
    location=int(r['x']),int(r['y'])
    if name[0]=='P':
        POINTS[location]=name
    else:
        RAYS[name]=location
assert len(POINTS)==1816 and len(RAYS)==22


def locate(x,y):
    if (x,y) in POINTS:
        return POINTS[x,y],0
    for tag,(a,b) in RAYS.items():
        if a-x==b-y and a>=x and (a-x)%2==0:
            return tag,(a-x)//2
    return 'U',0


def signature(tag,k=0):
    u,v,p,b,g=SIG[tag]
    db,dg=RATE[tag]
    return u,v,p,b+k*db,g+k*dg


def onset(tag,k):
    r=DATA[tag]
    return int(r['A'])+int(r['dA'])*k


def positions(w,d):
    x=y=0
    poses=[]
    assert len(w)==104 and len({w[i:]+w[:i] for i in range(104)})==104
    for h,next_h in zip(w,w[1:]+w[0]):
        poses.append((x,y,h))
        x+=(next_h=='E')-(next_h=='W')
        y+=(next_h=='N')-(next_h=='S')
    assert (x,y)==d
    return poses


POSES={d:positions(w,d) for d,w in WORDS.items()}


def geometry(d):
    u,v=d
    table=Counter()
    for i,(x,y,h) in enumerate(POSES[d]):
        for j,(a,b,g) in enumerate(POSES[d]):
            if h!=g:
                continue
            for dp in (-1,0,1):
                m,r=divmod(x-a-dp,u)
                if not r:
                    table[dp,y-b-m*v,i-j-104*m]+=1
    assert len(table)==1169
    assert max(abs(b) for _,b,_ in table)<=9
    assert max(abs(g) for _,_,g in table)<=446
    assert table[0,0,0]==104
    assert set(n for k,n in table.items() if any(k))==set(range(1,18))
    return table


HITS={d:geometry(d) for d in WORDS}


def frequency(s,t):
    u,v,p,b,g=s
    U,V,P,B,G=t
    return 0 if (u,v)!=(U,V) else HITS[u,v][P-p,B-b,G-g]


def pose(s,t):
    u,v,p,b,g=s
    q,i=divmod(t-g,104)
    x,y,h=POSES[u,v][i]
    return p+x+u*q,b+y+v*q,h


def classify(x,y,a,b):
    left,right=locate(x,y),locate(a,b)
    s,t=signature(*left),signature(*right)
    start=max(onset(*left),onset(*right))
    count=frequency(s,t)
    out=dict(first=left,second=right,anchors=(s,t),common_highway_time=start,
             eventual_count=count,lag_first_minus_second=s[-1]-t[-1] if s[:4]==t[:4] else None)
    if s[:2]==t[:2]:
        times=[start+j for j in range(104) if pose(s,start+j)==pose(t,start+j)]
        assert len(times)==count
        out['repeating_times']=times
    else:
        # At most one equal time per residue in the two highway tails.
        times=[]
        du,dv=s[0]-t[0],s[1]-t[1]
        for i in range(start,start+104):
            x1,y1,h1=pose(s,i)
            x2,y2,h2=pose(t,i)
            k,r=divmod(x2-x1,du) if du else divmod(y2-y1,dv)
            if not r and k>=0 and x1+du*k==x2 and y1+dv*k==y2 and h1==h2:
                times.append(i+104*k)
        out['isolated_times_after_both_onsets']=sorted(times)
    return out


def census():
    points=list(POINTS.values())
    constant=['U']+[r for r in RAYS if RATE[r]==(0,0)]
    moving=[r for r in RAYS if any(RATE[r])]
    assert len(constant)==10 and len(moving)==13
    assert len(set(SIG[r] for r in constant))==10
    assert all(SIG[r][:2]==(-2,-2) for r in constant)
    assert all(SIG[r][:2]!=(-2,-2) for r in moving)
    assert min(SIG[z][3] for z in points)==-96
    assert max(SIG[z][4] for z in points)==106117
    # A label with no parameter, a product of free choices, or a common index.
    counts=Counter()
    rules=[]
    rare=[]
    def record(kind,a,b,i=0,j=0):
        s,t=signature(a,i),signature(b,j)
        f=frequency(s,t)
        if not f:
            return
        same=s[:4]==t[:4]
        counts[same,f,kind]+=1
        rules.append((kind,a,i,b,j,f,int(same),s[-1]-t[-1] if same else ''))
        if f>=5 and not same:
            assert kind=='point' and a in SIG and b in SIG
            def xy(tag,n):
                return int(DATA[tag]['x'])-2*n,int(DATA[tag]['y'])-2*n
            p,q=sorted([xy(a,i),xy(b,j)])
            rare.append((f,*p,*q))

    # Compare finite records, sorted within each drift by clock.
    by_drift=defaultdict(list)
    for tag in points:
        by_drift[SIG[tag][:2]].append(tag)
    for group in by_drift.values():
        group.sort(key=lambda tag:SIG[tag][-1])
        for i,a in enumerate(group):
            for j in range(i+1,len(group)):
                b=group[j]
                if SIG[b][-1]-SIG[a][-1]>446:
                    break
                if abs(SIG[b][-2]-SIG[a][-2])<=9:
                    record('point',a,b)

    # Constant-signature sets, including the entire unread complement.
    for a in constant:
        for b in by_drift[-2,-2]:
            record('product',a,b)
    for a,b in combinations_with_replacement(constant,2):
        record('product',a,b)

    # Moving signatures against finite records. All distant terms fail
    # one of the necessary inequalities against every finite record.
    for a in moving:
        cutoff=165 if a=='R72' else 14
        if a=='R72':
            assert RATE[a]==(0,208) and signature(a,cutoff)[4]>106117+446
        else:
            assert RATE[a][0]==-4 and signature(a,cutoff)[3]<-96-9
        for i in range(cutoff):
            u,v,p,B,G=signature(a,i)
            for b in by_drift[u,v]:
                if abs(SIG[b][3]-B)<=9 and abs(SIG[b][4]-G)<=446:
                    record('point',a,b,i,0)

    # Pairs of moving rays. For equal slopes only j-i matters.
    for a,b in combinations_with_replacement(moving,2):
        if SIG[a][:2]!=SIG[b][:2]:
            continue
        if RATE[a]!=RATE[b]:
            assert 'R72' in (a,b)
            other=b if a=='R72' else a
            assert SIG['R72'][3]==13 and SIG[other][3]<=-52
            assert RATE[other][0]==-4
            continue
        limit=2 if a=='R72' else 15
        if a=='R72':
            assert a==b and 208*(limit+1)>446
        else:
            assert 4*(limit+1)-abs(SIG[b][3]-SIG[a][3])>9
        for k in range(1 if a==b else -limit,limit+1):
            record('diagonal',a,b,max(0,-k),max(0,k))

    assert len(rare)==159 and len(set(rare))==159
    assert max(abs(i) for r in rare for i in r[1:])==37
    assert not any(s and f not in {1,2,3,4,5,6,7,8,9,14,104} for s,f,k in counts)
    assert sum(v for (s,f,k),v in counts.items() if not s and k!='point')==14
    assert len({r[5] for r in rules})==18
    # Infinite zero sets occur for both path relations, also with touched cells.
    for same in (True,False):
        assert any(frequency(SIG[a],SIG[b])==0 and (SIG[a][:4]==SIG[b][:4])==same
                   for a in constant if a!='U' for b in points)
    summary=[]
    for f in list(range(1,18))+[104]:
        summary.append([f]+[counts[s,f,k] for s in (False,True)
                            for k in ('point','product','diagonal')])
    return sorted(rules),sorted(rare),summary


def report(generate=False):
    rules,rare,summary=census()
    def write(name,head,items):
        out=io.StringIO()
        w=csv.writer(out,lineterminator='\n')
        w.writerow(head.split())
        w.writerows(items)
        if generate:
            (ROOT/name).write_text(out.getvalue(),encoding='utf8')
        assert (ROOT/name).read_text(encoding='utf8')==out.getvalue(),name
    write('positive.csv','kind left i right j F same_path lag',rules)
    write('rare.csv','F x1 y1 x2 y2',rare)
    write('census.csv','F separate_points separate_products separate_diagonals common_points common_products common_diagonals',summary)
    print('All positive pairs classified.',len(rules),'disjoint rows.')
    print('Nonmerging pairs with 5 or more matches',len(rare))
    print('Exact 17-match pairs',[r[1:] for r in rare if r[0]==17])
    print('Column totals',[sum(col) for col in list(zip(*summary))[1:]])


if __name__=='__main__':
    if len(sys.argv)==5:
        for field,val in classify(*map(int,sys.argv[1:])).items():
            print(field,val)
    elif sys.argv[1:] in ([],['--generate']):
        report(len(sys.argv)==2)
    else:
        raise SystemExit('Use python3 -B classify.py [x1 y1 x2 y2]')

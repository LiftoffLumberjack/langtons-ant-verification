"""Cross-check the recorded results from the directory containing these files."""
import json, re
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")

def lines(path):
    return Path(path).read_text().splitlines()

def inputs(path):
    for line in lines(path):
        n,*v=map(int,line.split())
        pts=list(zip(v[::2],v[1::2]))
        assert len(v)==2*n and len(set(pts))==n
        yield pts

boards=list(inputs("boards.txt"))
deleted=list(inputs("deleted.txt"))
W=boards[-1]
assert W==[(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),
           (-6,-7),(-6,-6),(4,1),(-4,8),(2,9),(-2,8)]
assert len(boards)==17 and deleted==[W[:i]+W[i+1:] for i in range(13)]
codes=json.loads(Path("boards.json").read_text())
omit=[[] for _ in boards]
for row in lines('atlas.txt')[1:]:
    if row.startswith('omit '):
        i,x,y,s,t=map(int,row.split()[1:])
        omit[i].append((x,y,s,t))
for i,line in enumerate(lines('verified.txt')):
    key,src=line.split(' ',1)
    check=json.loads(src)
    assert key=='B'+str(i) and sorted(map(tuple,codes[key][0]))==sorted(boards[i])
    full=list(map(tuple,check["rays"]))+[(x,y,0,0) for x,y in check["exceptions"]]
    assert sorted(full)==sorted(omit[i]) and check["rays"], key
assert i==14 and sorted(omit[15])==[(-3,3,0,0),(-2,9,0,0)] and not omit[16]
print('Fifteen independent omission lists agree. The remaining starts have 2 and 0 omissions.')

def walk(black,n):
    x=y=h=0
    for _ in range(n):
        p=x,y
        yield p
        h=(h+(-1 if p in black else 1))%4
        black.symmetric_difference_update([p])
        x+=(0,1,0,-1)[h]
        y+=(1,0,-1,0)[h]

witness={p for i,p in enumerate(W) if 2860>>i&1}
assert list(walk(witness,74362))[-1]==(107,0)
q=lines('corridors.txt')
assert q[1:3]==['width 107 mask 2860 time 74361 point (107,0)','rays 1128']
rays=[tuple(map(int,z.split())) for z in q[3:]]
assert len(rays)==len({z[:4] for z in rays})==1128
assert all(abs(s)==abs(t)==1 and abs(v)<=107 and r==u%4 and (u-v)%2==0
           for s,t,v,r,u in rays)
print("Width witness reproduced. All 1,128 ray keys distinct.")

def orientations(shape):
    for sign in [1,-1]:
        rows=[(sign*x,y) for x,y in shape]
        for _ in range(4):
            yield rows
            rows=[(-y,x) for x,y in rows]

A=9977+40*104
blank=list(walk(set(),A+104))
assert max(max(abs(x),abs(y)) for x,y in blank)<200
for shapes,path,N,L in [(boards,'placements.txt',666741,8368),(deleted,'delete-log.txt',517109,6480)]:
    counts=[]
    for stop in (A,A+104):
        sites=set(blank[:stop])
        counts.append(sum(len({(x-a,y-b) for x,y in sites for a,b in shape})
                          for board in shapes for shape in orientations(board)))
    rows=lines(path)
    assert counts==[N,N+L] and f'finite={N} families={L} ' in rows[-1]
    ids=[]
    for row in rows:
        if row.startswith('exception '):
            m=re.fullmatch(r'exception (\d+) rot=0 shift=0,0 contact=(\d+)',row)
            idx,time=map(int,m.groups())
            assert time==next(t for t,p in enumerate(blank) if p in shapes[idx])
            ids.append(idx)
    assert sorted(ids)==(list(range(17)) if shapes is boards else [])
    print(path, N, 'finite placements and', L, 'families.')

M=set(W[:10])
S=M|{(0,6)}
assert set(boards[15])==S
first={}
for i,p in enumerate(walk(M.copy(),1232)):
    if p not in M: first.setdefault(p,i)
assert first.pop((0,6))==804 and len(first)==316
s=list(walk(S.copy(),250290))
assert s[-1]==(-129,120) and all(max(abs(x),abs(y))<=128 for x,y in s[:-1])
assert (s.index((0,6)),s.index((4,1)))==(804,1215)
assert (-3,3) not in s and (-2,9) not in s
assert 'first=316 second=796830 families=6952 ' in lines("Early.txt")[-1]
print("316 early contact sites. The first read outside the square on S is at time 250,289.")

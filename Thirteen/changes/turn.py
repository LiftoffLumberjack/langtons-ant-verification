#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the exceptional added-mark family for the 13-square board.

From the changes directory run python3 turn.py. Read Changes.md for why two
adjacent walks certify the whole ray. No Lean data or CSV assumptions are used.
"""
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

MARKS = [(2,9),(-4,8),(-2,8),(-3,1),(4,1),(-5,-1),(-4,-2),(-3,-2),
         (-9,-6),(-6,-6),(-8,-7),(-6,-7),(-7,-8)]
BASE = set(MARKS) - {MARKS[11], MARKS[3]}
P = (-84,94)
R = 104
START = 31168
T = 52520
U = 57928
END = 62608
D = (-2,2)
E = (-2,-2)

def add(p,d=D):
    return p[0]+d[0],p[1]+d[1]

def h(p):
    return p[1]-p[0]

def q(p):
    return -p[0]-p[1]

def shifted(b,d):
    return {add(p,d) for p in b}

def walk(blacks, start, length):
    p, v = start
    b = blacks.copy()
    trace = []
    for _ in range(length):
        trace.append(p)
        x,y = v
        v = (-y,x) if p in b else (y,-x)
        b ^= {p}
        p = add(p,v)
    return b,(p,v),trace

def check():
    with Path(__file__).with_name("pair.csv").open() as f:
        a=[r for r in csv.reader(f) if r[-2]=='T']
    assert a==[['11','3','28080','2','46','31168','-84','94','62608','3','T','52520']]
    initial = ((0,0),(0,1))
    b,s,visited = walk(BASE,initial,START)
    c,t,block = walk(b,s,R)
    assert s[0]==P and t==(add(P),s[1])
    assert P not in b and P not in visited and P not in BASE
    assert min(map(h,block))>46
    # Above height 46, colors and freshness repeat after one translation.
    for X,Y in [(b,c),(BASE|set(visited),BASE|set(visited)|set(block))]:
        assert all(h(z)<=50 for z in (shifted(X,D)^Y))
    # Two adjacent modified walks, at the common backward cut.
    b0,s0,f0=walk(b|{P},s,T)
    b1,s1,f1=walk(c|{add(P)},t,T+R)
    assert s0==s1
    assert min(map(h,f0))>46
    _,_,extended=walk(b0,s0,R)
    assert min(map(h,extended))>46
    assert f1==[add(z) for z in f0+extended]
    delta=b0^b1
    assert len(delta)==2438 and min(map(h,delta))==124
    # First walk turns back toward the far region at U.
    a,w,middle=walk(b0,s0,U-T)
    assert max(map(h,middle))==112
    a1,w1,middle1=walk(b1,s1,U-T)
    assert w1==w and middle1==middle and a1==a^delta
    # Consume one extra forward period. Above height 56 the shifted boards agree.
    m,v,cross=walk(a1,w1,R)
    assert v==(add(w[0]),w[1])
    assert min(map(h,cross))==61 and max(map(h,cross))==74
    assert max(map(h,m^shifted(a,D)))==56
    # The rest of the first walk stays above height 52. Its last period
    # repeats forever with southwest drift E, which has h(E) = 0.
    z,u,rest=walk(a,w,END-U-R)
    last,j,tail=walk(z,u,R)
    assert min(map(h,rest+tail))==61 and h(E)==0
    assert j==(add(u[0],E),u[1]) and q(E)==4
    low=min(map(q,tail))
    assert all(q(p)<low+4 for p in (last^shifted(z,E)))
    print("PASS  Double turn from (-84,94) with increment (-2,2).")

if __name__=='__main__':
    check()

"""Permanent highway classes for one additional black square on the eleven-mark board.
This is the strip-insertion argument from Verify-Density.py, adapted for
the two-hole trajectory. See Density.md and run exceptions.py separately.
Use python3 density.py to run the checks, including direct replay.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


def require(ok, *why):
    if not ok:
        raise ValueError(why)


# Use the complex plane for rotations. All coordinates encountered in
# complex arithmetic below are small exactly representable integers.
def xy(z):
    return int(z.real), int(z.imag)


def ray(z):
    return max(abs(int(z.real)), abs(int(z.imag)))


SEED = {(-3+1j), (-7-8j), (-8-7j), (-9-6j), (-6-7j), (4+1j), (-6-6j), 6j, (-5-1j), (-4-2j), (-3-2j)}
BLOCKS = [(2, 1, 108), (1, 1, 181), (7, 2, 69), (6, 2, 181), (2, 1, 44), (3, 1, 181), (3, 1, 44), (3, 1, 69), (7, 2, 181), (8, 2, 69), (2, 1, 108), (4, 1, 69)]
V = 'RRRRLLLLRLRRRRLRLLLLRRRRLRLLLLRL'
# Block, V offset, outward normal, u, v, exit signs, time bound D, lower cost L.
COMPASS = {1+1j:'NE',1-1j:'SE',-1-1j:'SW',-1+1j:'NW'}


class Walk:
    def __init__(self, black, p=0, h=1j):
        self.black = set(black)
        self.p, self.h = p, h

    def step(self):
        p = self.p
        left = p in self.black
        self.black.symmetric_difference_update((p,))
        self.h *= 1j if left else -1j
        self.p += self.h
        return 'L' if left else 'R'

    def word(self, steps):
        return ''.join(self.step() for _ in range(steps))


def decode():
    # Recover the four unspecified words from the first ordinary lap.
    ant = Walk(SEED)
    prefix = {0} | SEED
    for _ in range(6076):
        prefix.add(ant.p)
        ant.step()
    require((ant.p, ant.h) == (14-14j, 1j), 'prefix')
    fixed = {}
    for a, _, length in BLOCKS:
        require(ant.word(32*a) == V*a, 'wall')
        w = ant.word(length)
        require(fixed.setdefault(length, w) == w, 'inconsistent fixed word')
    require(len(fixed) == 4, 'missing fixed word')
    return fixed, max(map(ray, prefix))


@dataclass(frozen=True)
class Event:
    # Each occurrence is at p + n*s + i*jump for 0 <= i < a+b*n.
    # A fixed letter occurs exactly once, with jump=0.
    block: int
    offset: int
    p: complex
    h: complex
    s: complex
    jump: complex
    a: int
    b: int
    turn: str

    def edges(self):
        return ((self.p,self.s), (self.p + (self.a-1)*self.jump, self.s + self.b*self.jump))


def geometry(fixed):
    p, s, h = 14-14j, 4-4j, 1j
    events = []
    for j, (a,b,length) in enumerate(BLOCKS):
        anchor, entering = p, h
        for m, turn in enumerate(V):
            events.append(Event(j,m,p,h,s,4*entering,a,b,turn))
            h *= 1j if turn == 'L' else -1j
            p += h
        require((p,h) == (anchor+4*entering, entering), 'wall displacement')
        p = anchor + a*4*entering
        s += b*4*entering
        for m, turn in enumerate(fixed[length]):
            events.append(Event(j,m,p,h,s,0,1,0,turn))
            h *= 1j if turn == 'L' else -1j
            p += h
    require((p,s,h) == (18-18j,4-4j,1j), 'lap displacement')
    return events


# All coordinates from here on use the frame centered at first contact.
# c0,d0 are deliberately smaller than 100,101. C=c-c0 and E=d-d0 are
# nonnegative. A triple (v,s,t) denotes v+s*C+t*E.
C0, D0 = 40, 41
XMIN, XMAX, PAD, CUT = -12, 16, 60, 64
YMIN, YMAX = -4*C0-PAD, 4*D0+PAD
PAST = 8


def dominates(p,q):
    # Sufficient for p(C,E) >= q(C,E) on the entire nonnegative quadrant.
    return all(a>=b for a,b in zip(p,q))


def clip(lo,hi):
    # Intersect a step-four progression of rows with the moving window,
    # rounding the endpoints of the window to the same residue.
    require(dominates(hi,lo), 'progression inverted',lo,hi)
    require(all((s-t)%4==0 for s,t in zip(lo,hi)), 'step residue')
    bottom = (YMIN+(lo[0]-YMIN)%4, -4, 0)
    top = (YMAX-(YMAX-lo[0])%4, 0, 4)
    # With b=2 the unrestricted expression can have coefficients 2.
    # For integer laps those slopes must still preserve the residue.
    require((lo[1]+lo[2])%4==0 and (2*lo[1])%4==0, 'parity')
    if (hi[0]<bottom[0] and dominates(bottom,hi)) or (lo[0]>top[0] and dominates(lo,top)):
        return None
    if dominates(bottom,lo):
        lo=bottom
    if dominates(hi,top):
        hi=top
    require(dominates(lo,bottom) and dominates(top,hi) and dominates(hi,lo), 'clip',lo,hi)
    for z,s,t in (lo,hi):
        if z < -CUT-4:
            require((s,t)==(-4,0), 'lower endpoint',z,s,t)
        elif z > CUT+4:
            require((s,t)==(0,4), 'upper endpoint',z,s,t)
        else:
            require(-CUT+4<z<CUT-4 and (s,t)==(0,0), 'interior endpoint',z,s,t)
    return lo[0],hi[0]


def prior_board(events, prefix_radius, case):
    j,m,r,u,v,escape,delay,increment = case
    A,B,_ = BLOCKS[j]
    require(B in (1,2) and (C0+D0+1-A)%B==0, 'starting parity')
    n0 = (C0+D0+1-A)//B
    require(n0>PAST and prefix_radius-(4*n0+u)<XMIN, 'early prefix')
    # Previous laps k >= 9 cannot reach x >= -12. Endpoint bounds are
    # checked by main(). They hold at every lap, including lap zero.
    require(28-4*(PAST+1)-u<XMIN and 28-u<=XMAX, 'old activity')
    trigger, black, tally = None, set(), 0
    for k in range(PAST+1):
        for e in events:
            partial = k==0 and e.block==j
            if k==0 and (e.block>j or (partial and not e.jump)):
                continue
            # c,d index a copy in the triggering block. k is the number
            # of laps back from n. Local coordinates at copy 0.
            X,Y = xy((e.p+(n0-k)*e.s)/r)
            X -= 4*n0+u
            Y -= DY*n0+v+4*C0
            sx,sy = xy(e.s/r)
            sx -= 4
            sy -= DY
            dx,dy = xy(e.jump/r)
            count = e.a + e.b*(n0-k)
            require(count>0 and sx<=0 and sx+e.b*dx<=0, 'bad drift')
            if partial:
                require((dx,dy)==(0,4), 'trigger direction')
                if e.offset==m:
                    require((X,Y+4*C0,sx,sy)==(0,0,0,0),'trigger location')
                    require(trigger is None,'second trigger')
                    trigger = e.h/r
            # The entire horizontal projection shifts monotonically
            # left or stays put. Intersect with x>=XMIN.
            left,right = sorted([(X,sx),(X+(count-1)*dx,sx+e.b*dx)])
            if right[0] < XMIN:
                continue
            require(right[1]==0 and right[0]<=XMAX, 'right bound')
            require(left[0]<=XMIN or left[1]==0, 'left bound')
            xrows = range(right[0],max(XMIN,left[0])-1,-4)
            # Endpoints' derivatives are first calculated per unit n.
            # Then n=n0+(C+E)/B, with the common subtraction of 4*C.
            def row(z,t):
                require(t%B==0, 'nonintegral coefficient')
                q = (z,t//B-4,t//B)
                require(B==2 or (q[1]%4==0 and q[2]%4==0), 'residue')
                return q
            f = row(Y,sy)
            if partial:
                # Copies i<c count in full. The last one i=c contributes
                # precisely those V letters preceding offset m.
                g = (Y+4*(C0-1+int(e.offset<m)),0,0)
                require(sy==0,'partial y slope')
            else:
                g = row(Y+(count-1)*dy,sy+e.b*dy)
            if dy<0:
                f,g=g,f
            interval=clip(f,g)
            if interval is None:
                continue
            low,high=interval
            for x in xrows:
                tally += 1
                for y in range(low,high+1,4):
                    require((x,y)!=(0,0), 'premature trigger')
                    black.symmetric_difference_update((complex(x,y),))
    require(trigger is not None, 'missing trigger')
    black.add(0)
    return black,trigger,tally


def check_trace(case,black,heading):
    # The anchor is shorter than the one in the draft. 12 cycles give
    # ample room for a half-plane disjoint from every pre-contact read.
    j,m,r,u,v,direction,D,L = case
    T = D+(C0-100)*L+(D0-101)*76
    require(T>0,'anchor duration')
    drift = 2*direction/r
    require(drift.real==2 and abs(drift.imag)==2, 'bad exit normal')
    ant = Walk(black,0,heading)
    pos,hd,turns = [],[],[]
    proof_time=T+11*104
    for t in range(proof_time+104):
        if t==proof_time:
            saved=ant.black.copy()
        x,y=xy(ant.p)
        require(x>=XMIN and YMIN<=y<=YMAX, 'outside checked area',t,x,y)
        pos.append(ant.p)
        hd.append(ant.h)
        turns.append(ant.step())
    pos.append(ant.p)
    hd.append(ant.h)
    # Record the oriented crossing edges. Record departures, not arrivals,
    # when measuring the number of extra steps per tile.
    def crossings(k):
        return [(int(z.real),int((q-z).imag)) for z,q in zip(pos,pos[1:])
                if min(z.imag,q.imag)==k-1 and max(z.imag,q.imag)==k]
    nums=[]
    for k,cost in [(-CUT,L),(CUT,76)]:
        log=crossings(k)
        require(log and log==crossings(k+4),'crossing logs differ',j,m,k)
        require(sum(k<=z.imag<k+4 for z in pos[:-1])==cost,'tile duration')
        require(all((z.imag<k)==(z.imag<k+4) for z in (pos[0],pos[-1])),
                'start or finish inside tile')
        nums.append(len(log))
    # One common y translation (possibly zero) applies to the entire
    # tail. Everything up to T is below the guard in the x coordinate.
    tail=pos[T:]
    require(all(z.imag < -CUT for z in tail)
            or all(-CUT+4 <= z.imag < CUT for z in tail)
            or all(z.imag >= CUT+4 for z in tail), 'tail uses copied band')
    for t in range(T,proof_time+1):
        require((pos[t]+drift,hd[t])==(pos[t+104],hd[t+104]),'bad cycle pose')
        if t<proof_time:
            require(turns[t]==turns[t+104],'bad cycle turns')
    word=turns[-104:]
    require(all(word!=word[i:]+word[:i] for i in range(1,104)),'shorter period')
    fence=int(min(z.real for z in pos[proof_time:-1]))
    require(fence>max(XMAX,max(z.real for z in pos[:T])), 'insufficient guard')
    old={z+drift for z in saved if z.real>=fence}
    new={z for z in ant.black if z.real>=fence+2}
    require(old==new,'forward half-plane fails',j,m)
    return T,*nums,fence


# Slot, position in V, time at the reference copy.
CASES=[(0,0,4710),(0,12,6328),(2,12,6092),(4,12,6484),(6,12,6484),
       (9,12,6168),(10,0,4710),(10,12,6328),(11,12,6224)]

def direct(case,black,h):
    # Recompute the whole unmodified board for three choices of the
    # two parameters. This is a diagnostic, outside the induction.
    j,m,r,u,v,*_=case
    a,b,_=BLOCKS[j]
    for c,d in ((C0,D0),(C0+1,D0+3),(C0+10,D0+14)):
        n,rem=divmod(c+d+1-a,b)
        require(rem==0,"parity")
        t=6076+256*n*n+2584*n+32*c+m
        t+=sum(32*(a0+b0*n)+k for a0,b0,k in BLOCKS[:j])
        mark=r*complex(4*n+u,DY*n+v+4*c)
        ant=Walk(SEED)
        for i in range(t):
            require(ant.p!=mark,"early read")
            ant.step()
        require((ant.p,ant.h)==(mark,h*r) and mark not in ant.black,"pose",j,m,t)
        local={(z-mark)/r for z in ant.black}
        actual={z for z in local if z.real>=XMIN and -4*c-PAD<=z.imag<=4*d+PAD}
        def rows(y):
            if y < -CUT:return [y-4*(c-C0)]
            if y < -CUT+4:return range(y,y-4*(c-C0)-1,-4)
            if y < CUT:return [y]
            if y < CUT+4:return range(y,y+4*(d-D0)+1,4)
            return [y+4*(d-D0)]
        expected={complex(x,w) for x,y in map(xy,black) for w in rows(y)}
        require(actual|{0}==expected,"replay",j,m,c,d)

def main():
    global D0,YMAX,DY
    import exceptions as ref
    require(SEED=={complex(*p) for p in ref.FIXED|{(0,6),(4,1)}} and BLOCKS==ref.PLAN,"same input")
    fixed,prefix_radius=decode()
    events=geometry(fixed)
    require(all(ray(p)<=28 and ray(s)<=4 for e in events for p,s in e.edges()),"envelope")
    require(sum(32*a+k for a,b,k in BLOCKS)==2840 and sum(32*b for a,b,k in BLOCKS)==512,"duration")
    require(len(set((j,m) for j,m,t in CASES))==len(CASES),"duplicate")
    slope=constant=0
    print("block offset vector u v dy c0 d0 start low high fence")
    for j,m,t in CASES:
        e=next(e for e in events if e.block==j and e.jump and e.offset==m)
        r=e.jump/(4j)
        u,v=xy(e.p/r)
        DY=xy(e.s/r)[1]
        require(e.s/r==complex(4,DY) and DY in (-4,0) and e.turn=="R","geometry")
        D0=40 if e.b==2 and e.a%2 else 41
        YMAX=4*D0+PAD
        L=60 if m else 32
        drift=r*(1+1j if m else 1-1j)
        case=(j,m,r,u,v,drift,t+(100-C0)*L+(101-D0)*76,L)
        board,h,_=prior_board(events,prefix_radius,case)
        result=check_trace(case,board,h)
        print(j,m,COMPASS[drift],u,v,DY,C0,D0,*result,flush=True)
        direct(case,board,h)
        require(e.a+e.b*82>C0+D0,"empty")
        slope+=e.b
        constant+=e.a-C0-D0
    print("From n=82, number per double lap:",slope,"n +",constant)
    print("Lower asymptotic density",Fraction(slope,128))
if __name__=="__main__":main()

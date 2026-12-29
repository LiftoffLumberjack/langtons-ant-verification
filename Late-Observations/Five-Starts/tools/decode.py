"""Convenience decoder, standard library only. See Lean/Optimal.lean for proof."""
import argparse
from pathlib import Path
from generate_clock import forms,window

# Initial board index, B, C and D for the first event time 256 k² + Bk + C + Du.
parameters = {
 'even':(0,728,-1106,-48), 'odd':(1,728,-1358,-80),
 'earlierEven':(-18,728,-730,-48), 'earlierOdd':(-17,728,-722,-48),
 'isolated':(-4,808,-200,0)}
lookup={}
for kind,rows in forms.items():
    for phase in range(len(rows)):
        coeff=window(rows,phase)
        key=tuple(c%32 for a,b,c in coeff)
        if key in lookup:raise RuntimeError('Ambiguous key')
        lookup[key]=kind,phase,coeff

def decode(gaps):
    key=tuple(d%32 for d in gaps)
    if key not in lookup:raise ValueError('Unrecognized gap residues')
    kind,r,coeff=lookup[key]
    k=next((d-c)//a for d,(a,b,c) in zip(gaps,coeff) if a and not b)
    u=next(((d-a*k-c)//b for d,(a,b,c) in zip(gaps,coeff) if b),0)
    n0,B,C,D=parameters[kind]
    if k<0 or u<0 or (n0 in (-18,-17) and u>2):
        raise ValueError('Out-of-range parameters')
    if any(d<=0 or d!=a*k+b*u+c for d,(a,b,c) in zip(gaps,coeff)):
        raise ValueError('Gaps fail the affine checks')
    t=256*k*k+B*k+C+D*u+sum(a*k+b*u+c for a,b,c in forms[kind][:r])
    return n0+2*u,t

def extract(tape):
    if set(tape)-set('LR'):raise ValueError('Use only R and L')
    starts=[]
    i=-1
    for _ in range(5):
        i=tape.find('RLRLRRLL',i+1)
        if i<0:raise ValueError('Fewer than five complete occurrences')
        starts.append(i)
    return starts,[b-a for a,b in zip(starts,starts[1:])]

def main():
    p=argparse.ArgumentParser(description='Recover a sufficiently late covering index and time.')
    g=p.add_mutually_exclusive_group(required=True)
    g.add_argument('--tape',type=Path,help='Text file containing turns in order')
    g.add_argument('--gaps',type=int,nargs=4,metavar=('A','B','C','D'))
    args=p.parse_args()
    try:
        if args.tape:
            s,gaps=extract(''.join(args.tape.read_text().split()))
            print('Word offsets',*s)
        else:gaps=args.gaps
        print('Gaps',*gaps)
        n,t=decode(gaps)
        print('Board index',n)
        print('Absolute first word time',t)
        if args.tape:print('Recording begins at move',t-s[0])
        print('Valid for sufficiently late recordings of a covering member only.')
    except ValueError as e:p.error(str(e))
if __name__=='__main__':main()

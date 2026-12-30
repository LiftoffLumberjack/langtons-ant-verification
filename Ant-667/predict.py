#!/usr/bin/env python3
"""Compute the sharp merger for any exterior board and any interior board in the theorem."""
from candidates import rows, target
from argparse import ArgumentParser

def contact(l,h):
    n=l+h
    return 256*n*n+3064*n+32*l+8729

def delay(b,e):
    if not target(b,e):raise ValueError('not a 667 family')
    return 3208*b+277000 if e==27 else 3736*b+423228

def lag(l,b,e):
    if not target(b,e):raise ValueError('not a 667 family')
    return 534*b-140*l-26096 if e==27 else 6*b-140*l-194968

def realize(j,k=0):
    """Return (l,h,b,e) realizing signed lag j. k is any nonnegative index."""
    if j%8!=4 or k<0:raise ValueError('require j = 4 mod 8 and k >= 0')
    z=j//8
    s=abs(z)+k
    l=38-4*z+12*s
    b=33382-92*z+280*s
    return (l,b+21-l,b,21)

def clocks(l,h,b,e):
    if not (l>=30 and h>=29 and l%4==2 and h%2==1 and b>0 and b%4==2 and e>0 and e%2==1 and (b<30 or e<29)):
        raise ValueError('need one interior board followed by one exterior board within the stated congruences')
    C=contact(l,h)
    A=C+3602*l+3774*h+149006
    D=contact(b,e)
    if target(b,e) and b+e==l+h:
        B=D+delay(b,e)
        return C,D,A,B,A-667,B-667,-13,-4*(l+h)-31,2
    for v,w,m,c,t,i,j,x,y,d in rows('Other'):
        if (b,e,l+h)==(v,w,m):
            B=c+t
            return C,D,A,B,A+i,B+j,x,y,d
    return None

if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('board',type=int,nargs='*',metavar='integer',help='l h b e')
    ap.add_argument('--lag',type=int,help='construct a board pair with this lag (4 mod 8)')
    ap.add_argument('--index',type=int,default=0,help='nonnegative member of the construction')
    opt=ap.parse_args()
    try:
        if opt.lag is not None:
            if opt.board:ap.error('choose either four parameters or --lag')
            p=realize(opt.lag,opt.index)
        elif len(opt.board)==4:p=tuple(opt.board)
        else:ap.error('use l h b e, or --lag j [--index k]')
        event=clocks(*p)
    except ValueError as err:ap.error(str(err))
    print('Interior',p[:2],' Exterior',p[2:])
    if event is None:print('No eventual agreement in absolute poses under any time shift.')
    else:
        C,D,A,B,U,V,x,y,d=event
        print('First reads',C,D)
        print('Highway onsets',A,B)
        print('First permanent agreement',U,V,'at',(x,y),'facing',('north','east','south','west')[d])
        print('Signed lag (interior clock minus exterior clock)',U-V)

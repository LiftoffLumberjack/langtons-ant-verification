"""Exact predictions for the merging-path theorem. No simulation or floating point."""
import sys

def contact(l,h):
    n=l+h
    return 256*n*n + 3064*n + 32*l + 8729

def delay(l,h):
    return 3602*l + 3774*h + 149006

def pair(l,h,d=1):
    if any(type(v) is not int for v in (l,h,d)) or not (
        l>=30 and l%4==2 and h%2==1 and d>0 and h-4*d>=29):
        raise ValueError("Require L = 30 + 4a, d >= 1, H odd >= 29 + 4d.")
    n=l+h
    a,b=contact(l,h),contact(l+4*d,h-4*d)
    A,B=a+delay(l,h),b+delay(l+4*d,h-4*d)
    m=38*l+1604
    if b-a!=128*d or A-B!=560*d:
        raise ArithmeticError("inconsistent clocks")
    return (l,h,d,a,b,A,B,A-m,B-m,-4*l-53,-4*n-22,m)

if __name__=='__main__':
    if len(sys.argv) not in (3,4): raise SystemExit('usage: python3 predict.py L H [d]')
    l,h,d,a,b,A,B,U,V,x,y,m=pair(*map(int,sys.argv[1:]))
    for name,c,t,r,z in [('Western',a,A,U,l),('Eastern',b,B,V,l+4*d)]:
        print(name,'mark',(4*z-1,-4*(l+h)-24),'first read',c,'first common pose',r,'highway',t)
    print('Common pose',(x,y),'east,',m,'moves before each highway')
    print('Previous site',(x-1,y),'south on western start and north on eastern start')
    print('Compare western time t to eastern time t minus',A-B)

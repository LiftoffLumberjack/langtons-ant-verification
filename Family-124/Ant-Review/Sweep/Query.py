"""Use the combined exclusion tables. This file does not rerun the proof generators."""
from Complete import rules,limits,E,labels,visits,test,Path,sys
from AxisData import applies
def classify(q):
    old=test(q)
    if 'Unresolved' not in old:return old
    if applies(q):return 'Proved highway by Axis.cpp.'
    if q[1]==0:return 'Proved highway by East.cpp.'
    (n,j,fixed,c,m),_,_=visits(q,(0,0))[0]
    if not fixed:
        _,b,_=E.PLAN[j]
        for s in (-1,1):
            if (j,s,m) not in labels:continue
            L=s*(c-int(b==2 or s<0)*n)
            H=n-L
            if min(L,H)<32:continue
            i=labels[j,s,m]
            for l,h,p,r,label in rules[i]:
                if L>=l and H>=h and (L-l)%p==(H-h)%r==0:
                    info=old.split('Unresolved')[0]
                    if label=='Half':
                        t=4622*L+5586*H+436587
                        return info+f'Proved southwest highway by Half.cpp. Translation starts {t} moves after contact at ({-4*n-39},123), facing north.'
                    return info+f'Proved highway by {label}, base ({l},{h}), strides ({p},{r}).'
            assert L<limits[i][0] or H<limits[i][1]
    for line in Path('probe.txt').read_text().splitlines():
        if q==tuple(map(int,line.split()[:2])):
            return old.split('Unresolved')[0]+'Proved highway by separate direct replay. '+line
    return old
if __name__=='__main__':
    if len(sys.argv)!=3:raise SystemExit('Run python3 -B Query.py x y')
    print(classify(tuple(map(int,sys.argv[1:]))))

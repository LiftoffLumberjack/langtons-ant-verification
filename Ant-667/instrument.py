"""Build the two enlarged checks from the included unmodified threshold proof.

All source substitutions must match exactly once. The main loops take only
representatives with southwest drift, independently rechecked in replay.py.
"""
from pathlib import Path
import csv

ROOT=Path(__file__).resolve().parent
BASE=ROOT/'Ant-30-29'
def old(stem):
    with (BASE/(stem+'.csv')).open() as f:
        return [tuple(map(int,row.values())) for row in csv.DictReader(f)]
def selected(stem):
    ix=7 if stem=='Outside' else 6
    return [r for r in old(stem) if r[ix:ix+2]==(-2,-2)]
def replace(src,original,new):
    assert src.count(original)==1,original
    return src.replace(original,new)
def source(stem):
    s='#include "Window.hpp"\n'+(BASE/(stem+'.cpp')).read_text()
    def line(prefix):
        z=[l for l in s.splitlines() if l.strip().startswith(prefix)]
        assert len(z)==1
        return z[0]
    s=replace(s,line('puts('),' window667::header();')
    s=replace(s,line('printf('),'' if stem=='Outside' else ' // Additional checks have already emitted the record.')
    if stem=='Outside':
        s=replace(s,'     auto z=ps[t];','''     window667::check(L,H,C,t,u,v,j,t,0,0,0,[&](int r){
         auto z=ps.at(t-r);return trace124::P{z.x,z.y,z.d};
     });''')
        s=replace(s,' for(int l=2;l<=146;l+=4)for(int h=1;h<=161;h+=2)\n  if(l<30||h<29)run(l,h);',
                  '\n'.join(' run(%d,%d);'%r[:2] for r in selected(stem)))
    else:
        assert stem=='Exterior'
        s=replace(s,line('L,H,dL,speed-dL,'),'')
        s=replace(s,line('fin.x,fin.y,margin,'),'')
        s=replace(s,' separate(groups);',''' separate(groups);
 assert(band.back()>=nc);
 int first=stop;
 while(first>0 && band[first-1]==band.back())--first;
 if(window667::target(L,H)){
    assert((L==74&&H==27)||(L==78&&H==21));
    assert(step==16 && type==2 && speed==4 && dL==4 && nc==14);
    assert(fin.x==0 && fin.y==-16 && inc==(H==27?12832:14944));
    assert(t>=669 && first<=t-668);
    for(int i=t-668;i<=stop;i++)assert(band.at(i)==band.back());
 }
 window667::check(L,H,contact,t,delta.x,delta.y,stop,t-first,inc,margin,nc,[&](int r){
    auto z=path.at(t-r);return trace124::P{z.p.x,z.p.y,z.h};
 });''')
    return s
def cuts():
    lines=iter((BASE/'cuts.txt').read_text().splitlines())
    wanted={(4*l-1,-4*(l+h)-24) for l,h,*_ in selected('Exterior')}
    result=[]
    for header in lines:
        x,y,step,kind,stop,count=map(int,header.split())
        block=[header]+[next(lines) for _ in range(count)]
        if (x,y) in wanted:
            wanted.remove((x,y))
            result.extend(block)
    assert not wanted
    return ('\n'.join(result)+'\n').encode()

if __name__=='__main__':
    import sys
    if sys.argv[1:] not in (['Outside'],['Exterior'],['cuts']):raise SystemExit('use Outside, Exterior or cuts')
    print(cuts().decode() if sys.argv[1]=='cuts' else source(sys.argv[1]),end='')

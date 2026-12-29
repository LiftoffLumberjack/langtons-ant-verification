"""Additional independent walks outside the finite window, one per exterior ray."""
from pathlib import Path
import tempfile,subprocess,os,csv,sys
from predict import root,rows,contact,delay,lookup,extend,rays
if not __debug__: raise SystemExit('Enable assertions')
def trial():
    pts=[]
    for l,h,a,b,*_ in rays():
        k=(257-l-h)//(a+b)
        while (l+k*a)%4!=2 or (h+k*b)%2!=1:k-=1
        L,H=l+k*a,h+k*b
        assert k>=5 and (L>146 or H>161)
        pts.append((L,H))
    assert len(set(pts))==32
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'stress'
        s=(root/'Outside.cpp').read_text().split('int main(){')[0]
        s+='int main(){ puts("L,H,C,T,x,y,heading,dx,dy,stop");\n'
        s+=''.join('run(%d,%d);\n'%p for p in pts)+'}\n'
        source=Path(d)/'stress.cpp'
        source.write_text(s)
        subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O3',str(source),'-o',str(exe)],check=True)
        data=subprocess.check_output([str(exe)])
    records=list(csv.reader(data.decode().splitlines()))[1:]
    assert len(records)==len(pts)
    for p,r in zip(pts,records):
        l,h,c,t,x,y,d,u,v,stop=map(int,r)
        assert p==(l,h) and c==contact(l,h)
        assert lookup(l,h)==(t,x,y,d,u,v)
    return data
if __name__=='__main__':
    sys.stdout.buffer.write(trial())

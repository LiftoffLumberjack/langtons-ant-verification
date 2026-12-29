"""Test the Lean executable against separately simulated R/L recordings.
Requires LEAN_PATH to contain the built proof modules. With --generate
only, regenerate the small set of example tape files under the package."""
from pathlib import Path
import csv,os,sys,subprocess,tempfile
from decode import extract,decode
root=Path(__file__).resolve().parents[1]
word='RLRLRRLL'
base={(-3,-2),(-4,-2),(-5,-1),(-3,1),(-9,-6),(-8,-7),(-7,-8),(-6,-7),
      (-6,-6),(4,1),(-4,8),(2,9),(-2,8)}
def walk(n,cut):
    black=base | {(12+2*n,66+2*n),(13+2*n,68+2*n),(17+2*n,71+2*n)}
    assert len(black)==16
    x,y,vx,vy=0,0,0,1
    tape=[]
    for t in range(cut+180000):
        p=(x,y)
        if p in black:
            black.remove(p)
            vx,vy=-vy,vx
            if t>=cut:tape.append('L')
        else:
            black.add(p)
            vx,vy=vy,-vx
            if t>=cut:tape.append('R')
        x+=vx
        y+=vy
    return ''.join(tape)
def hits(tape):
    v=tape.find(word)
    while v!=-1:
        yield v
        v=tape.find(word,v+1)
def main():
    if not __debug__:raise RuntimeError('Use Python without -O')
    generate='--generate' in sys.argv
    with open(root/'tools/keys.csv') as f:
        keys={tuple(int(r['residue_'+x]) for x in 'abcd') for r in csv.DictReader(f)}
    observed=set()
    assert len(keys)==28
    first=1_300_000
    with tempfile.TemporaryDirectory() as folder:
        tests=[]
        cases=[-18,-17,-16,-15,-14,-13,-4,0,1,2,9,10]
        for n in cases:
            tape=walk(n,first)
            starts=list(hits(tape))
            assert len(starts)>=16
            for phase in range(4 if n==-4 else 6):
                start=0 if phase==0 else starts[phase-1]+1
                # Shift the cut anywhere between the preceding and first markers.
                if phase%2:start=(start+starts[phase])//2
                if phase==2:start=starts[phase]
                cut=first+start
                first5=starts[phase:phase+5]
                sig=tuple((b-a)%32 for a,b in zip(first5,first5[1:]))
                assert sig in keys
                observed.add(sig)
                if n in (-13,-4,0,2) and phase==0:
                    example=root/'Examples'/('n'+str(n)+'.txt')
                    content=tape[:starts[9]+8]+'\n'
                    if generate:example.write_text(content)
                    else:assert content==example.read_text()
                    print('n=%d cut=%d markers=%s'%(n,cut,first5),flush=True)
                tail=tape[start:starts[phase+9]+8]
                s,gaps=extract(tail)
                assert decode(gaps)==(n,cut+s[0])
                tests.append((tail,f'{n},{cut},{n}'))
                if phase==0:
                    tests.extend([(tape[:starts[4]+7],'?,?,?'),
                                  (tape[:starts[4]+8],f'{n},{cut},?'),
                                  (tape[:starts[9]+7],f'{n},{cut},?')])
        assert observed==keys
        assert len(tests)==106
        print('12 simulated boards, 70 ten-marker recordings, all 28 signatures, 36 boundary tests.',flush=True)
        if generate:return
        files=[]
        for j,(turns,_) in enumerate(tests):
            path=Path(folder)/(str(j)+'.txt')
            path.write_text(turns)
            files.append(str(path))
        args=[os.environ.get('LEAN','lean'),'-j2','-s','65536','--run',str(root/'Lean/ReadTape.lean')]
        lines=subprocess.check_output(args+files,text=True).splitlines()
        assert len(lines)==len(tests),(len(lines),lines[:3])
        for i,(actual,(_,expected)) in enumerate(zip(lines,tests)):
            assert actual==expected,(i,actual,expected)
        print('PASS. Both Lean decoders returned every expected answer on',len(lines),'recordings.')
if __name__=='__main__':main()

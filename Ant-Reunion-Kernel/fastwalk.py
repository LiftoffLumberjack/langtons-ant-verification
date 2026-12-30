from pathlib import Path
import re
def checkpoints(root):
    pat=r'^def e(\d+) : .*? := \(\((-?\d+), (-?\d+)\), ⟨(\d+), (\d+), (\d+), ⟨(\d+), (\d+), (\d+)⟩⟩, (\d+), (\d+)\)$'
    for f in sorted((root/'Cert1').glob('Walks*.lean')):
        src=f.read_text()
        if f.stem=='Walks00':
            src=re.sub(r'def gmid7 .*?(?=def e8 :)','theorem v7 : e7.2.1.finish.Valid [e7.1] := by\n  have hp : placed e7.2.1 e7.2.2.1 e7.2.2.2 = e7.1 := by decide\n  rw [← hp]; exact Grid.one_sound e7.2.1 e7.2.2.1 e7.2.2.2 (by decide +kernel)\n',src,flags=re.S)
        matches=re.findall(pat,src,re.M)
        assert len(matches)==src.count('by decide +kernel')>0
        batches=[]; steps=0
        for row in matches:
            if not batches or steps>=110000:
                name='WalkProof'+f.stem[-2:]+'a'+str(len(batches))
                batches.append((name,[]));steps=0
            batches[-1][1].append(row);steps+=int(row[6])
        for name,rows in batches:
            out=['import Checkpoints','open Reunion AntSurgery','set_option maxHeartbeats 0','set_option maxRecDepth 40000','namespace '+name]
            for row in rows:
                i,_,_,x,y,bd,t,p,h,bx,by=map(int,row)
                tag='s'+str(i)
                rec=f'⟨{x}, {y}, {bd}, ⟨{t}, {p}, {h}⟩⟩'
                g=1<<(192*by+bx);d=0
                prev='(beginFrame '+tag+')'
                chunk=256
                forward=[]
                ix=len(out)
                for j in range(1,t+1):
                    k=192*y+x
                    d=(d+(3 if (g>>k)&1 else 1))%4
                    g ^= 1<<k
                    x+=[0,1,0,-1][d];y+=[1,0,-1,0][d]
                    if j%chunk==0 and t-j>=16:
                        step=tag+'_'+str(j)
                        out.append(f'private abbrev {step} : Frame := ⟨{x}, {y}, {d}, {hex(g)}⟩')
                        out.append(f'private theorem test_{step} : segment {tag} {chunk} {prev} {step} = true := by decide +kernel')
                        forward.append(f'  refine combine {tag} {chunk} {t-j} {prev} {step} test_{step} ?_')
                        prev=step
                out.insert(ix,f'private def {tag} : Example := ⟨{rec},{bx},{by},{x},{y}⟩')
                out.extend([f'private theorem {tag}_ok : {tag}.test = true := by',
                    f'  refine checked_example {tag} (by decide +kernel) ?_',*forward,'  unfold pass','  decide +kernel',
                    f'theorem ok{i} : Grid.one {rec} {bx} {by} = true := by',
                    f'  have ok := {tag}_ok','  unfold Example.test at ok','  rw [Bool.and_eq_true] at ok','  exact ok.1'])
                old=f'e{i}.2.2.2 (by decide +kernel)'
                assert old in src
                src=src.replace(old,f'e{i}.2.2.2 {name}.ok{i}')
            out.append('end '+name)
            (root/(name+'.lean')).write_text('\n'.join(out)+'\n')
        f.write_text(''.join('import '+n+'\n' for n,_ in batches)+src)
if __name__=='__main__':checkpoints(Path('pure'))

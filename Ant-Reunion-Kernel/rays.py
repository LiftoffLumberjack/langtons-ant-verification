from pathlib import Path
import re
def rays(root):
    for f in sorted((root/'Cert1').glob('Rays*.lean')):
        src=f.read_text()
        pat=r'def rec(\d+) : Grid.Record := ⟨(\d+), (\d+), (\d+), ⟨(\d+), (\d+), (\d+)⟩⟩\ntheorem one_\d+ : Grid.one rec\d+ (\d+) (\d+) = true := by decide \+kernel'
        rows=re.findall(pat,src)
        assert len(rows)*2==src.count('decide +kernel')>0
        for row in rows:
                i,x,y,bd,t,p,h,bx,by=map(int,row)
                name='RayProof'+str(i)
                out=['import ZonesFast','open Reunion AntSurgery Fast','set_option maxHeartbeats 0','set_option maxRecDepth 50000','namespace '+name]
                ox,oy=x,y
                direction=1 if i==7 else h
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
                out.extend([f'theorem clear{i} : clear {tag} {direction} {t} (beginFrame {tag}) := by',
                    *[line.replace('combine '+tag,f'cjoin {tag} {direction}') for line in forward],
                    '  unfold clear','  decide +kernel'])
                x,y=ox,oy
                g=1<<(192*by+bx)
                d=w=a=b=0
                def z(j):
                    out.append(f'private abbrev z{j} : Z := ⟨{j},{x},{y},{d},{hex(g)},{hex(w)},{a},{b}⟩')
                z(0)
                steps=[]
                size=128
                for j in range(1,t+107):
                    px=(w>>(16*103))&255
                    py=(w>>(16*103+8))&255
                    a=a+1 if j>104 and (x+2,y+2)==(px,py) else 0
                    b=b+1 if j>104 and (x,y)==(px+2,py+2) else 0
                    w=x+256*y+65536*(w%(1<<1680))
                    k=192*y+x
                    d=(d+(3 if (g>>k)&1 else 1))%4
                    g ^= 1<<k
                    x+=[0,1,0,-1][d];y+=[1,0,-1,0][d]
                    if j%size==0:
                        z(j)
                        args=f'{ox} {oy} {t} {size}'
                        out.append(f'private theorem tz{j} : zp {args} z{j-size} z{j} = true := by decide +kernel')
                        steps.append(f'  refine zjoin {args} {t+106-j} z{j-size} z{j} tz{j} ?_')
                out.extend([f'theorem zone{i} : zs {ox} {oy} {t} {t+106} z0 := by',*steps,'  unfold zs','  decide +kernel','end '+name])
                (root/(name+'.lean')).write_text('\n'.join(out)+'\n')
                src='import '+name+'\n'+src
                src=re.sub(rf'(theorem one_{i} : .*? := )by decide \+kernel',rf'\g<1>{name}.ok{i}',src)
                src=re.sub(rf'(theorem zone_{i} : .*? := )by decide \+kernel',rf'\g<1>by'+('\n  unfold zoneAndClearBelow' if i==7 else '\n  unfold zoneAndClear')+f'\n  rw [Bool.and_eq_true]\n  exact ⟨{name}.zone{i}, {name}.clear{i}⟩',src)
        assert 'decide +kernel' not in src
        f.write_text(src)
if __name__=='__main__':rays(Path('pure'))

// Family 124. Run with Node.js. No third-party dependencies.
'use strict'
const fs = require('node:fs')
const path = require('node:path')
const assert = require('node:assert/strict')
// Before first contact use the shared eleven-square trajectory.
// Bit 0 holds the current color. Bit 1 temporarily holds the parity
// of the last block's flips, so XOR recovers its initial colors.
const data = (function(){
const R=1550,W=3101,base=new Uint8Array(W*W),board=new Uint8Array(W*W)
const seen=new Uint8Array(W*W),prev=[]
function safe(p){
 if(p<W||p>=W*(W-1)||p%W===0||p%W===W-1)throw Error('boundary')
}
const cell=(x,y)=>(y+R)*W+x+R,dx=[0,1,0,-1],dy=[1,0,-1,0],step=[W,1,-W,-1],letters='NESW'
for(let [x,y] of [[-3,-2],[-4,-2],[-5,-1],[-3,1],[-9,-6],[-8,-7],[-7,-8],[-6,-7],[-6,-6],[4,1],[0,6]])base[cell(x,y)]=1
let basePos=cell(0,0),dir=0,time=0
let trace=new Int32Array(4000001),hd=new Uint8Array(4000001),jobs=[],result=[]
for(let l=2;l<=146;l+=4)for(let h=1;h<=161;h+=2)if(l<30||h<29)jobs.push([l,h])
jobs.push([96,3],[30,29])
jobs.sort(([a,b],[c,d])=>a+b-c-d||a-c)
for(let [l,h] of jobs){
 let n=l+h,T=256*n*n+3064*n+32*l+8729,q=cell(4*l-1,-4*n-24)
 while(time<T){safe(basePos);seen[basePos]=1;dir=(dir+(base[basePos]?3:1))&3;base[basePos]^=1;basePos+=step[dir];time++}
 if(q!==basePos||base[q]||seen[q])throw Error('contact')
 board.set(base);board[q]=1
 let p=q,d=dir,pass=false
 for(let i=0;i<=4000000;i++){
  safe(p);trace[i]=p;hd[i]=d
  if(i>=104&&i%16384===0&&d===hd[i-104]){
   let delta=p-trace[i-104],v=Math.round(delta/W),u=delta-v*W
   if(Math.abs(u)===2&&Math.abs(v)===2){
    let ok=true
    for(let j=i-104;j<i;j++)board[trace[j]]^=2
    for(let j=i-104;j<i&&ok;j++){
     let z=trace[j],x=z%W-R,y=Math.floor(z/W)-R
     for(;Math.abs(x)<=R&&Math.abs(y)<=R;x+=u,y+=v,z+=delta){
      let b=board[z],a=(Math.abs(x+u)>R||Math.abs(y+v)>R)?0:board[z+delta]&1
      if(((b&1)^(b>>1))!==a){ok=false;break}
     }
    }
    for(let j=i-104;j<i;j++)board[trace[j]]^=2
    if(ok){
     let t=i-104
     while(t>0&&hd[t-1]===hd[t+103]&&trace[t+103]-trace[t-1]===delta)t--
     let z=trace[t],x=z%W-R,y=Math.floor(z/W)-R,w=Array.from(hd.subarray(t,t+104),z=>letters[z]).join('')
     if(!t)throw Error('earliest')
     if((l===14&&h===15)||(l===18&&h===11)){
        const steps=[]
        for(let j=0;j<=652;j++)steps.push([trace[t-j]%W-R,Math.floor(trace[t-j]/W)-R,letters[hd[t-j]]].join(','))
        prev.push(steps)
     }
     result.push([l,h,t,x,y,u,v,w])
     pass=true;break
    }
   }
  }
  d=(d+(board[p]?3:1))&3;board[p]^=1;p+=step[d]
 }
 if(!pass)throw Error('no highway '+l+' '+h)
}
if(prev[0].slice(0,652).join()!==prev[1].slice(0,652).join()||
 prev[0][651]!=='-15,-143,S'||prev[0][652]!=='-15,-142,E'||prev[1][652]!=='-15,-142,W')throw Error('651')
return result})();

const rayTable = `2 97 0 2 3084 8 8
6 93 0 2 3952 0 -8
10 89 0 6 20608 24 -24
18 81 0 4 11088 16 0
22 77 0 8 40192 32 32
74 25 4 0 12816 -16 -16
78 21 4 0 14944 0 -16
82 17 4 0 10552 -16 16
86 13 4 0 9240 0 -16
90 9 4 0 11520 -16 -16
94 5 4 0 8984 0 -16
96 3 2 0 4496 8 0
98 1 2 0 4496 8 0
10 91 0 6 20608 24 -24
18 83 0 4 11088 16 0
22 79 0 8 40192 32 32
74 27 4 0 12832 0 -16
78 23 4 0 14616 -16 16
82 19 4 0 15180 16 -16
86 15 4 0 13008 -16 16
94 7 4 0 18628 -16 16
10 93 0 6 20608 24 -24
26 77 0 8 30376 32 32
22 83 0 8 40192 32 32
14 103 0 2 6496 8 -8
26 91 0 16 98888 64 64
106 11 4 0 19440 16 0
22 97 0 8 33428 32 0
26 95 0 8 34440 0 -32
26 97 0 16 84456 -64 64
26 99 0 16 98888 64 64
26 137 0 16 84456 -64 64`;

function classifyData(data,r32){
const entries=new Map(data.map(row=>[row.slice(0,2).join(','),row])), key=a=>a.join(','), letters='NESW';
const eq=(a,b)=>key(a)===key(b),check=(p,what)=>{if(!p)throw Error('Failed: '+what)};
const allWords=new Map();
function normalize([l,h,t,x,y,u,v,w]){
 check(w.length===104&&Math.abs(u)===2&&Math.abs(v)===2,'bad form')
 let i=0,min=w,n=1;
 for(let j=1;j<104;j++){
   let s=w.slice(j)+w.slice(0,j)
   if(s===min)n++
   if(s<min){i=j;min=s;n=1}
 }
 check(n===1,'imprimitive')
 let dr=key([u,v]);
 if(!allWords.has(dr))allWords.set(dr,min)
 check(allWords.get(dr)===min,'multiple shapes')
 for(let j=1;j<=i;j++){
   let z=letters.indexOf(w[j]);x+=[0,1,0,-1][z];y+=[1,0,-1,0][z]
 }
 let p=(x%2+2)%2,b=y-v*(x-p)/u,f=i-104*(x-p)/u
 return {l,h,t,dr,p,b,f,D:key([u,v,p]),K:key([u,v,p,b])}
}
check(data.length===989&&entries.size===989,'coverage')
let jobs=data.filter(([l,h])=>l%4===2&&(l<30||h<29)).map(normalize)
check(jobs.length===987,'count')
let I=normalize(entries.get('30,29'))
check(I.dr==="-2,-2"&&I.b===-267&&I.p===0&&I.f===-650,'interior')
let isInterior=(z)=>z.D==='-2,-2,0'&&z.b<=-267&&(z.b+267)%8===0;
let rays=r32.trim().split('\n').map(s=>{
 let [l,h,a,b,dt,dx,dy]=s.split(' ').map(Number)
 let r=entries.get(key([l,h]))
 let [,,t,x,y,u,v,w]=r
 let stride=a===2?2:1, trials=[]
 let j=0
 for(;l+a*j<=146&&h+b*j<=161;j++){
   if((l+a*j)%4!==2)continue
   let e=entries.get(key([l+j*a,h+j*b]))
   check(e[2]===t+dt*j,"delay")
   trials.push([e,j])
 }
 for(let [e,k] of trials)check(eq(e,[l+a*k,h+b*k,t+k*dt,x+k*dx,y+k*dy,u,v,w]),'overlap '+e.slice(0,2))
 if((l+a*j)%4!==2)j++
 let start=normalize([l+a*j,h+b*j,t+j*dt,x+j*dx,y+j*dy,u,v,w])
 let end=normalize([l+a*(j+stride),h+b*(j+stride),t+(j+stride)*dt,x+(j+stride)*dx,y+(j+stride)*dy,u,v,w])
 check(start.D===end.D,'parity')
 return {...start,dl:stride*a,dh:stride*b,dB:end.b-start.b,dF:end.f-start.f,base:key([l,h]),dt:dt*stride,overlap:trials.length}
})
let gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a)
function incompatible(x,a,y,b){
 let g=gcd(a,b)
 if(!g)return x!==y
 if((x-y)%g!==0)return true
 return (a>=0&&b<=0&&x>y)||(a<=0&&b>=0&&x<y)
}
let sync=[],open=0
for(let i=0;i<jobs.length;i++)for(let j=0;j<i;j++)if(jobs[i].K===jobs[j].K&&jobs[i].f===jobs[j].f)sync.push([jobs[i],jobs[j]])
for(let [i,r] of rays.entries()){
 check(r.dB!==0||r.dF!==0,'self')
 for(let a of jobs){
  if(a.D!==r.D||incompatible(a.b,0,r.b,r.dB))continue
  if(r.dB)check(r.f+(a.b-r.b)/r.dB*r.dF!==a.f,'point-sync')
  else check(incompatible(a.f,0,r.f,r.dF),'line-sync')
 }
 for(let t of rays.slice(0,i)){
  if(t.D!==r.D||incompatible(t.b,t.dB,r.b,r.dB))continue
  open++
  check(incompatible(t.f,t.dF,r.f,r.dF),'sync '+t.base+' '+r.base)
 }
}
check(sync.length===1&&eq(sync[0].map(x=>x.l).sort(),[14,18]),"unique")
check(rays.reduce((n,r)=>n+r.overlap,0)===473,'overlaps')
let infinite=[...new Set(rays.filter(r=>r.dB===0).map(r=>r.K))]
let groups=infinite.map(K=>({K,box:jobs.filter(x=>x.K===K).map(z=>[z.l,z.h]),tails:rays.filter(r=>r.K===K&&r.dB===0).map(x=>[x.l,x.h,x.dl,x.dh])}))
let hist={},cells={},examples={}
function count(u,v,p,b){
 let K=key([u,v,p,b]),D=key([u,v,p])
 if(infinite.includes(K)||isInterior({D,b}))return
 let m=jobs.filter(a=>a.K===K).map(a=>[a.l,a.h])
 for(let r of rays){
   if(D!==r.D||r.dB===0)continue
   let k=(b-r.b)/r.dB
   if(k>=0&&Number.isInteger(k))m.push([r.l+k*r.dl,r.h+k*r.dh])
 }
 if(!m.length)return
 let area=b>=2048?'high':b< -2048?'low':'middle'
 let name=area+':'+m.length;hist[name]=(hist[name]||0)+1
 if(!examples[name])examples[name]=[K,m]
 cells[K]=m
}
for(let u of [-2,2])for(let v of [-2,2])for(let p of [0,1])for(let b=-2176;b<2176;b++)count(u,v,p,b)
check(jobs.every(z=>Math.abs(z.b)<2048)&&rays.every(z=>Math.abs(z.b)<2048&&(!z.dB||128%z.dB===0)),'range')
return {rays,groups,hist,examples,sync,open,words:[...allWords],jobs,cells}
}

function makeClassifier(db){
const {P,R,W}=db
const pts=new Map(P.map(a=>[a.slice(0,2).join(),a.map(BigInt)])),tails=R.map(a=>a.map(BigInt))
const key=a=>a.slice(3,7).join(),inner=([l,h])=>l>=30n&&h>=29n
const onset=([l,h,t])=>256n*(l+h)**2n+3064n*(l+h)+32n*l+8729n+t
function get(l,h){
 if(l<=0n||h<=0n||l%4n!==2n||h%2n!==1n)throw Error('Use positive L equal to 2 modulo 4 and positive odd H.')
 if(inner([l,h]))return [l,h,3602n*l+3774n*h+149006n,-2n,-2n,0n,-31n-4n*(l+h),-650n]
 const a=pts.get([l,h].join());if(a)return a
 for(const [x,y,t,u,v,p,b,f,dl,dh,dt,db,df] of tails){
  const k=(l+h-x-y)/(dl+dh)
  if(k>=0n&&x+dl*k===l&&y+dh*k===h)return [l,h,t+dt*k,u,v,p,b+db*k,f+df*k]
 }
 throw Error('Missing progression')
}
function size(a){
 let n=0n
 if(a.slice(3,6).join()==='-2,-2,0'&&a[6]<=-267n&&(a[6]+267n)%8n===0n)n=1n+(-267n-a[6])/16n
 for(const z of pts.values())if(key(z)===key(a))n++
 for(const t of tails){
  if(t.slice(3,6).join()!==a.slice(3,6).join())continue
  const d=a[6]-t[6],s=t[11]
  if(!s){if(!d)return 'infinite'}
  else if(d%s===0n&&d/s>=0n)n++
 }
 return n.toString()
}
function pose(a,s){
 let [,,,u,v,x,y,f]=a
 const w=W[[u,v].join()],r=Number(((s-f)%104n+104n)%104n),q=(s-f-BigInt(r))/104n
 x+=q*u;y+=q*v
 for(let j=1;j<=r;j++){
  if(w[j]==='N')y++
  if(w[j]==='S')y--
  if(w[j]==='W')x--
  if(w[j]==='E')x++
 }
 return [x,y,w[r]]
}
function compare(a,b){
 const A=onset(a),B=onset(b)
 if(a[0]===b[0]&&a[1]===b[1])return [0n,0n,0n,0n,'N']
 if(key(a)!==key(b))return null
 const d=a[7]-b[7]
 if(d){
  const i=d>0n?d:0n,j=i-d
  const s=pose(a,i)
  if(s.join()!==pose(b,j).join())throw Error('phase')
  return [A+i,B+j,...s]
 }
 if(inner(a)&&inner(b)){
  const l=a[0]<b[0]?a[0]:b[0],s=38n*l+1604n
  return [A-s,B-s,-4n*l-53n,-4n*(a[0]+a[1])-22n,'E']
 }
 if(inner(a)||inner(b))return [A-667n,B-667n,-13n,-4n*(a[0]+a[1])-31n,'S']
 return [A-651n,B-651n,-15n,-143n,'S']
}
return {get,compare,key,onset,size,pose}
}

const cert=classifyData(data,rayTable)
const db={P:cert.jobs.map(a=>[a.l,a.h,a.t,...a.K.split(',').map(Number),a.f]),
 R:cert.rays.map(a=>[a.l,a.h,a.t,...a.K.split(',').map(Number),a.f,a.dl,a.dh,a.dt,a.dB,a.dF]),
 W:Object.fromEntries(cert.words)}
const f=makeClassifier(db)
function expect(ok,why){if(!ok)throw Error(why)}
expect(f.get(30n,29n).join()===['30','29',data.find(a=>a[0]===30&&a[1]===29)[2],-2,-2,0,-267,-650].join(),'interior')
function family(l,h){
 if(l===2&&h>=5||l===14&&h===7)return '2,2,1,0'
 if(l===10&&(h===11||h===17||h>=33)||h===19&&l>=34)return '2,-2,0,13'
 if(l===14&&(h===25||h===33||h>=37))return '2,-2,1,6'
 if(h===25&&l>=30)return '-2,-2,0,69'
 if(h===23&&l>=30&&l!==38)return '-2,2,0,-149'
 if(h===7&&l>=38)return '-2,2,0,173'
 if((h===15||h===17)&&l>=30||l===26&&h>=41&&(h-41)%8===0||
 ['2,1','6,1','6,5','14,5','22,5','22,17','26,5','26,17','18,17'].includes([l,h].join()))return '-2,2,1,-6'
}
const infinite=cert.groups.map(g=>g.K)
expect(infinite.length===7&&cert.rays.filter(r=>!r.dB).length===13,'seven')
for(let a of [...cert.jobs,...cert.rays]){
 let {l,h,K,D,b,f:off,dB=0,dF=0}=a
 let isRay='dB' in a
 expect((infinite.includes(K)?K:undefined)===family(l,h),'family '+l+','+h)
 if(isRay&&dB)for(let k of infinite){
  if(k.split(',').slice(0,3).join()!==D)continue
  let j=(Number(k.split(',')[3])-b)/dB
  expect(j<0||!Number.isInteger(j),'crossing')
 }
 let interior=D==='-2,-2,0'&&b<=-267&&(b+267)%8===0
 let early=(h===27&&l>=34)||(h===21&&l>=58)
 expect((interior&&off===-650)===early,'mixed '+l+','+h)
 if(early)expect(b===-31-4*(l+h)&&(!isRay||dB===-4*(a.dl+a.dh)&&dF===0),'sum')
 if(isRay&&D==='-2,-2,0'&&!early&&dB)expect(dB%8===0&&(b+267)%8!==0,'mixed tail')
}
expect(cert.open===15&&cert.sync[0].every(z=>z.l+z.h===29),'pair')
expect(Object.keys(db.W).length===4,'directions')
const finite=data.filter(([l,h])=>l%4===2&&(l<30||h<29))
for(let i=0;i<987;i++){
 let [l,h,t,x,y,u,v,w]=finite[i]
 let a=f.get(BigInt(l),BigInt(h))
 expect(f.pose(a,0n).join()===[x,y,w[0]].join(),'onset')
}
for(let r of cert.rays){
 expect(r.dl===4&&r.dh===0&&r.l===150&&r.h<29||
 r.dl===0&&r.l<30&&r.h>161&&r.h<=161+r.dh&&r.dh>0&&r.dh%2===0,'start')
 if(r.dh)expect(48%r.dh===0,'period')
}
for(let l=2;l<=150;l+=4)for(let h=1;h<=209;h+=2){
 if(l>=30&&h>=29||l<=146&&h<=161)continue
 const n=cert.rays.filter(r=>{
  let k=(l+h-r.l-r.h)/(r.dl+r.dh)
  return Number.isInteger(k)&&k>=0&&l===r.l+r.dl*k&&h===r.h+r.dh*k
 }).length
 expect(n===1,'partition')
}

const [first,second]=[f.get(14n,15n),f.get(18n,11n)]
assert.deepEqual(f.compare(first,second),[554106n,466650n,-15n,-143n,'S'])
assert.deepEqual([f.onset(first),f.onset(second)],[554757n,467301n])
assert.deepEqual(cert.hist,{'low:1':48,'low:2':4,'low:3':4,'middle:1':1105,'middle:2':72,'middle:3':56,'middle:13':1,'high:1':26})
assert.equal(cert.examples['middle:13'][0],'-2,-2,0,-1')
for (const [K,points] of Object.entries(cert.cells)) {
 for(const [l,h] of points) {
  const a=f.get(BigInt(l),BigInt(h))
  assert.equal(f.key(a),K)
  assert.equal(f.size(a),String(points.length))
 }
}
const report={
 witnesses:data.length, overlap:cert.rays.reduce((n,r)=>n+r.overlap,0),
 infiniteClasses:cert.groups.map(g=>({key:g.K,rectangleCount:g.box.length,tails_L_H_dL_dH:g.tails})),
 finiteBands:cert.hist, exceptionalClass:cert.examples['middle:13'],
 synchronizedExteriorPair:cert.sync[0], firstMatch:f.compare(first,second).map(String)
}
const files={
 'witnesses.csv':['L,H,T,x,y,u,v,headings',...data.map(a=>a.join(','))].join('\n')+'\n',
 'progressions.csv':'L,H,dL,dH,dT,dx,dy\n'+rayTable.trim().replaceAll(' ',',')+'\n',
 'results.json':JSON.stringify(report,null,2)+'\n'
}
const args=process.argv.slice(2)
const exporting=args.length===1&&args[0]==='--export'
for(const [name,content] of Object.entries(files)){
 const file=path.join(__dirname,name)
 if(exporting)fs.writeFileSync(file,content)
 else assert.equal(fs.readFileSync(file,'utf8').replaceAll('\r\n','\n'),content,name)
}
const fragment=makeClassifier.toString()+'\nconst f=makeClassifier('+JSON.stringify(db)+')'
if(exporting){
 const out=path.join(__dirname,'calculator.html')
 const html=fs.readFileSync(out,'utf8').replaceAll('\r\n','\n')
 fs.writeFileSync(out,html.replace(/\/\/ BEGIN CLASSIFIER[\s\S]*?\/\/ END CLASSIFIER/,()=> '// BEGIN CLASSIFIER\n'+fragment+'\n// END CLASSIFIER'))
}
assert.ok(fs.readFileSync(path.join(__dirname,'calculator.html'),'utf8').replaceAll('\r\n','\n').includes(fragment.replaceAll('\r\n','\n')),'calculator data and engine')
console.log('PASS. 989 witnesses, 473 overlaps, 13 constant-anchor progressions, 7 infinite classes.')
console.log('First permanent match for (14,15) and (18,11):',report.firstMatch.join(', '))
if(args.length&&!exporting){
 if(args.length!==4||!args.every(x=>/^\d+$/.test(x)))throw Error('Expected L1 H1 L2 H2')
 const [l,h,m,k]=args.map(BigInt)
 const a=f.get(l,h),b=f.get(m,k)
 console.log('Keys:',f.key(a),f.key(b),'Class sizes:',f.size(a),f.size(b))
 console.log('First permanent match (clock1,clock2,x,y,heading):',f.compare(a,b)?.join(', ')??'none')
}


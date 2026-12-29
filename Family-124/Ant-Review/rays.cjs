'use strict'
// Node.js checker. No external packages.
const check=b=>{if(!b)throw Error("failed assertion")};
const marks=[[-3,-2],[-4,-2],[-5,-1],[-3,1],[-9,-6],[-8,-7],[-7,-8],[-6,-7],[-6,-6],[4,1],[0,6]]
const plan=[[2,1,108],[1,1,181],[7,2,69],[6,2,181],[2,1,44],[3,1,181],[3,1,44],[3,1,69],[7,2,181],[8,2,69],[2,1,108],[4,1,69]];
function enumerate(){
const Z=1024,W=2*Z,O=Z*(1+W),D=[W,1,-W,-1],board=new Uint8Array(W*W),seen=new Uint8Array(W*W)
const X=p=>(p&(W-1))-Z,Y=p=>(p>>11)-Z;
let p=O,h=0
for(let [x,y] of marks)board[O+x+y*W]=1
function move(){seen[p]=1;h=(h+1+2*board[p])&3;board[p]^=1;p+=D[h]}
for(let t=0;t<6076;t++)move()
let prev=[],out=[]
for(let n=0;n<=65;n++){
 check(X(p)==14+4*n&&Y(p)==-14-4*n&&h==0)
 if(n<64){for(let t=0;t<2840+512*n;t++)move();continue}
 for(let j=0;j<12;j++){
  let [a,u,l]=plan[j],e=a+u*n
  for(let c=0;c<=e;c++){
    let g=c==e?u:c<32?0:u==2&&Math.abs(c-n)<32?1:c>u*n-32?u:-1
    for(let m=0;m<(c==e?l:32);m++){
      if(g>=0&&!seen[p]){
        check(!board[p])
        let x=X(p),y=Y(p)
        if(n==64)prev.push([j,c,g,m,x,y])
        else{
          let [r,b,d,i,v,w]=prev[out.length]
          check(r==j&&c==b+g&&d==g&&i==m)
          let dx=x-v,dy=y-w
          check(Math.max(Math.abs(dx),Math.abs(dy))==4)
          let k=Math.ceil((641-Math.max(Math.abs(v),Math.abs(w)))/4)
          out.push([v+dx*k,w+dy*k,dx,dy,64+k,j,b+g*k,g,m])
        }
      }
      move()
    }
  }
 }
}
check(out.length==8720)
return out
}
const Z=2048,W=2*Z,O=Z*(W+1),D=[W,1,-W,-1],T=4000000;
const X=p=>(p&4095)-Z,Y=p=>(p>>12)-Z;
const R=p=>Math.max(Math.abs(X(p)),Math.abs(Y(p)));
const U=(p,s)=>s===1?X(p):s===-1?-X(p):s===W?Y(p):-Y(p);
const b=new Uint8Array(W*W), path=new Int32Array(T+1), heads=new Uint8Array(T+1),changed=new Int32Array(400000),seed=new Int32Array(160000);
let count=0,size=0,lap=[],p=O,h=0;
function run(t){
 for(let i=0;i<t;i++){
  check(R(p)<Z-2);changed[count++]=p;
  h=(h+1+2*b[p])&3;b[p]^=1;p+=D[h]
 }
 check(count<changed.length)
}
function setup(M){
 for(let [x,y] of marks){let z=O+x+y*W;b[z]=1;changed[count++]=z}
 run(6076)
 for(let n=0;n<=M;n++){
  check(p==O+(14+4*n)*(1-W)&&h==0)
  let l=0
  for(let j=0;j<count;j++){let z=changed[j];if(b[z]){changed[l++]=z;b[z]=0}}
  count=l;lap[n]=changed.slice(0,l)
  for(let j=0;j<l;j++)b[changed[j]]=1
  if(n<M)run(2840+512*n)
 }
 for(let i=0;i<count;i++)b[changed[i]]=0
}
let start,hd,stop,side,drift,low,total=0,dx,dy;
function sample(r,k){
 let [x,y,v,w,n0,row,c0,g,m]=r
 dx=v;dy=w
 let n=n0+k,c=c0+g*k
 check(c>=0&&c<=plan[row][0]+n*plan[row][1])
 p=O+(14+4*n)*(1-W);h=0
 const A=lap[n];count=A.length;changed.set(A)
 for(let i=0;i<count;i++)b[A[i]]=1
 let t=32*c+m
 for(let j=0;j<row;j++)t+=32*(plan[j][0]+n*plan[j][1])+plan[j][2]
 run(t)
 check(R(p)<Z-1&&X(p)==x+dx*k&&Y(p)==y+dy*k&&!b[p])
 changed[count++]=p;b[p]=1
}
function travel(r,k,lim=T){
 sample(r,k);start=p;hd=h;size=0
 for(let j=0;j<count;j++){let z=changed[j];if(b[z]){seed[size++]=z;b[z]=0}}
 check(size<seed.length)
 let top=0
 for(let i=0;i<size;i++){let z=seed[i];b[z]=1;top=Math.max(top,R(z))}
 side=drift=0
 let t=0
 for(;t<lim;t++){
   path[t]=p
   if((t&255)===0&&R(p)>=Z-140)break
   if((t&255)===0&&t>=416&&D[h]===path[t-104]-path[t-105]&&R(p)>top+6){
    let d=p-path[t-104],a=X(O+d),b0=Y(O+d)
    if(Math.abs(a)===2&&Math.abs(b0)===2&&p-path[t-416]===4*d){
     for(let s of [a/2,W*(b0/2)]){
      if(U(p,s)<=top+6)continue
      low=Z
      for(let j=t-104;j<t;j++)low=Math.min(low,U(path[j],s))
      if(low<=top)continue
      let pass=true
      for(let j=t-104;j<t;j++)b[path[j]]^=2
      for(let j=t-104;j<t&&pass;j++){
       for(let z=path[j];R(z)<Z-6;z+=d)if((b[z]^(b[z]>>1)^b[z+d])&1){pass=false;break}
      }
      for(let j=t-104;j<t;j++)b[path[j]]^=2
      if(pass){side=s;drift=d;break}
     }
     if(side)break
    }
   }
   h=(h+1+2*b[p])&3;b[p]^=1;p+=D[h]
 }
 for(let j=0;j<t;j++)b[path[j]]=0
 for(let j=0;j<size;j++)b[seed[j]]=0
 stop=t;total+=t
 return side!==0
}
const single=(()=>{
const base=new Int32Array(25),diff=new Int32Array(25),ax=new Int32Array(25),ay=new Int32Array(25),far=new Int32Array(25)
for(let i=-2;i<=2;i++)for(let j=-2;j<=2;j++){
 let a=12+5*i+j
 base[a]=(i>>1)*(i%2===0)+(j>>1)*(j%2===0)*W
 ax[a]=i%2;ay[a]=j%2;diff[a]=ax[a]+ay[a]*W
 far[a]=base[a]+diff[a]
}
function tag(z,K,L,B){
 const x=X(z),y=Y(z),a=Math.abs(x),b=Math.abs(y),v=Math.abs(a-b)<=B?a:b
 return 12+5*Math.sign(x)*((a>=K)+(a>=L))+Math.sign(y)*((v>=K)+(v>=L))
}
function pump(K,w,B){
 const L=K+w
 let first=tag(start,K,L,B),last=tag(path[stop],K,L,B)
 if(diff[first]||base[first]*4!==dx+dy*W)return 1
 if(diff[last]||U(O+base[last],side)!==1)return 2
 let active=-1,prev=first,near=[],high=[],t=1
 while(t<=stop){
  let q=path[t],a=prev,d=tag(q,K,L,B);prev=d
  if(d!==last&&(t>=stop-104||U(q,side)>=low))return 3
  if(a!==d){
   if(!diff[a]===!diff[d])return 4
   let u=diff[a]?a:d,f=u===a?d:a
   let i=ax[u],j=ay[u],left=base[f]===base[u]
   if(!left&&base[f]!==far[u])return 5
   let s=left?K:L,z=path[t-1],x=i?X(z)*i:Y(z)*j,y=i?X(q)*i:Y(q)*j
   if(Math.min(x,y)!==s-1||Math.max(x,y)!==s)return 6
   if(active!==u){
     if(near.length!==high.length)return 7
     near.length=high.length=0;active=u
   }
   let record=((X(z)-s*i+4096)*8192+(Y(z)-s*j+4096))*16384+q-z
   let v=left?near:high,e=left?high:near
   if(e.length>v.length&&e[v.length]!==record)return 8
   v.push(record)
  }
  let jump=1
  if(!diff[d]){
    let x=Math.abs(X(q)),y=Math.abs(Y(q)),lo=Math.min(x,y),hi=Math.max(x,y)
    let dist=hi<K?K-hi:lo>=L?lo-L+1:0
    if(!dist&&lo<K&&hi>=L&&hi-lo>B)dist=Math.min(K-lo,hi-L+1,Math.ceil((hi-lo-B)/2))
    if(dist>1){
      jump=2*dist-1
      if(d!==last)jump=Math.min(jump,stop-104-t,2*(low-U(q,side))-1)
    }
  }
  t+=jump
 }
 return near.length===high.length?0:9
}
function extend(n){
 let t=stop
 for(let i=1;i<=104*n;i++){
    let z=path[t+i-104]+drift
    if(R(z)>=Z-8)return false
    path[t+i]=z
 }
 stop+=104*n;low+=n*2
 return true
}
function retry(allow,options){
 for(let j=0;j<=1;j++){
   for(let [K,B] of options){
     for(let d of allow){
       if(4*d>B)continue
       let a=pump(K,4*d,B)
       if(!a)return [d,K,B,j*80,stop,side,drift]
       if(a===1||a===2||a===3||a===6)break
     }
   }
   if(j===0&&!extend(80))break
 }
 return null
}
const regular=[[320,64],[320,156],[320,40],[244,80],[402,80],[202,64],[452,64]]
function finish(ray,old){
 const d=old[4]
 let z=[d,320,64,0,old[1],old[2],old[3]],done=[]
 if(!d){
   if(!travel(ray,0))return []
   z=retry([1,2,4,8],regular)
   if(!z)return []
 }
 done.push(z)
 for(let i=1;i<z[0];i++){
    if(!travel(ray,i))break
    let more=retry([z[0]],regular)
    if(!more)break
    done.push(more)
 }
 return done
}
let extraGrid=new Uint8Array(W*W)
function when(r,k){
 let n=r[4]+k,t=32*(r[6]+k*r[7])+r[8]
 for(let j=0;j<r[5];j++)t+=32*(plan[j][0]+n*plan[j][1])+plan[j][2]
 return t
}
function prior(group,n,k,p0,K,B){
 let w=4*p0,L=K+w
 check(K>B&&B>=w)
 let v=n+k
 let ids=group.map((r,i)=>[when(r,k),i]).sort((a,b)=>a[0]-b[0])
 let fail=new Set()
 for(let j=1;j<=9;j++){
   let P=O+(14+4*v)*(1-W),Q=P+j*w*(1-W),N=v+j*p0,H=0,J=0,c=0,t=0,u=0
   check(lap[v]&&lap[N]&&Z>4*N+100)
   let toggle=z=>{c+=1-2*extraGrid[z];extraGrid[z]^=1}
   let expand=z=>{
     let t=tag(z,K,L,B),d=w*diff[t],a=z+j*w*base[t]
     toggle(a)
     if(d)for(let f=1;f<=j;f++)toggle(a+f*d)
   }
   for(let z of lap[v])expand(z)
   for(let z of lap[N])toggle(z)
   for(let z of lap[v])b[z]=1
   let seq=[],face=[]
   for(let [time,i] of ids){
     check(t<=time)
     while(t<time){check(R(P)<=4*v+100);H=(H+1+2*b[P])&3;b[P]^=1;seq.push(P);P+=D[H];t++}
     check(b[P]==0)
     seq.push(P);face.push(H)
   }
   for(let z of seq)b[z]=0
   for(let z of lap[v])b[z]=0
   for(let z of lap[N])b[z]=1
   let idx=0,F=0;t=0
   for(let [time,i] of ids){
     let r=group[i],at=when(r,k+j*p0)
     check(r[4]==n&&u<=at)
     while(t<time){expand(seq[idx++]);t++}
     let A=seq[idx++]
     while(u<at){check(R(Q)<=4*N+100);toggle(Q);J=(J+1+2*b[Q])&3;b[Q]^=1;Q+=D[J];u++}
     check(face[F++]===J);let a=tag(A,K,L,B)
     check(A===O+r[0]+r[1]*W+k*(r[2]+W*r[3])&&Q===A+j*p0*(r[2]+W*r[3])&&!b[Q])
     if(c||diff[a]||4*base[a]!=r[2]+W*r[3])fail.add(i)
   }
   b.fill(0);extraGrid.fill(0)
 }
 return group.filter((r,i)=>!fail.has(i))
}
return {finish,prior,pump}})()
const doubleCut=(()=>{
const base=new Int32Array(81),diff=new Int32Array(81),ax=new Int32Array(81),ay=new Int32Array(81),far=new Int32Array(81),which=new Int32Array(81)
for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++){
 let a=40+9*i+j
 let A=Math.trunc(i/2),B=Math.trunc(j/2)
 let anti=Math.abs(i)%2&&Math.abs(j)%2&&Math.abs(i)!==Math.abs(j)
 ax[a]=i%2;ay[a]=anti?-(j%2):j%2
 base[a]=A+(B+(anti?j%2:0))*W
 diff[a]=ax[a]+ay[a]*W;far[a]=base[a]+diff[a]
 which[a]=Math.abs(ax[a]?i:j)===3
}
const M=640
function tag(z,K,L,B){
 const x=X(z),y=Y(z),a=Math.abs(x),b=Math.abs(y)
 const m=M+1
 const v=Math.abs(a-b)<=B?a:Math.abs(a+b-M)<=B?M-a:b
 const A=(a>=K)+(a>=L)+(a>=m-L)+(a>=m-K)
 const C=(v>=K)+(v>=L)+(v>=m-L)+(v>=m-K)
 return 40+9*Math.sign(x)*A+Math.sign(y)*C
}
function pump(K,w,B){
 const L=K+w
 let first=tag(start,K,L,B),last=tag(path[stop],K,L,B)
 if(diff[first]||base[first]*2!==dx+dy*W)return 1
 if(diff[last]||U(O+base[last],side)!==2)return 2
 let active=-1,prev=first,near=[],high=[],t=1
 while(t<=stop){
  let q=path[t],a=prev,d=tag(q,K,L,B);prev=d
  if(d!==last&&(t>=stop-104||U(q,side)>=low))return 3
  if(a!==d){
   if(!diff[a]===!diff[d])return 4
   let u=diff[a]?a:d,f=u===a?d:a
   let i=ax[u],j=ay[u],left=base[f]===base[u]
   if(!left&&base[f]!==far[u])return 5
   let s=which[u]?M+1-(left?L:K):(left?K:L),z=path[t-1],x=i?X(z)*i:Y(z)*j,y=i?X(q)*i:Y(q)*j
   if(Math.min(x,y)!==s-1||Math.max(x,y)!==s)return 6
   if(active!==u){
     if(near.length!==high.length)return 7
     near.length=high.length=0;active=u
   }
   let record=((X(z)-s*i+4096)*8192+(Y(z)-s*j+4096))*16384+q-z
   let v=left?near:high,e=left?high:near
   if(e.length>v.length&&e[v.length]!==record)return 8
   v.push(record)
  }
  let x=Math.abs(X(q)),y=Math.abs(Y(q)),lo=Math.min(x,y),hi=Math.max(x,y)
  function safe(a){return a<K?K-a:a>=M+1-K?a-M+K:a>=L&&a<=M-L?Math.min(a-L+1,M+1-L-a):0}
  let a0=Math.abs(x-y),b0=Math.abs(x+y-M)
  let jump=Math.min(2*safe(x)-1,a0<=B?B+1-a0:a0-B,b0<=B?B+1-b0:b0-B)
  if(a0>B&&b0>B)jump=Math.min(jump,2*safe(y)-1)
  if(jump>1){
    if(d!==last)jump=Math.min(jump,stop-104-t,2*(low-U(q,side))-1)
    t+=jump
  }else t++
 }
 return near.length===high.length?0:9
}
function extend(n){
 let t=stop
 for(let i=1;i<=104*n;i++){
    let z=path[t+i-104]+drift
    if(R(z)>=Z-8)return false
    path[t+i]=z
 }
 stop+=104*n;low+=n*2
 return true
}
function pairtest(r,k){
 if(!travel(r,k))return null
 for(let j=0;j<2;j++){
    for(let [K,B] of [[160,96],[198,80]]){
     if(pump(K,8,B)===0)return [4,K,B,j*80,stop,side,drift]
    }
    if(j===0&&!extend(80))break
 }
 return null
}
function dualPass(r,z){
 const l=z.length,step=l?z[0][0]:0,out=[]
 if(step===l&&step)return out
 if(step===8)return out
 for(let k=0;k<4;k++){
    if(l&&k%step<l)continue
    let v=pairtest(r,k)
    if(v===null)break
    out.push([k,v])
 }
 return out
}
let extraGrid=new Uint8Array(W*W)
function when(r,k){
 let n=r[4]+k,t=32*(r[6]+k*r[7])+r[8]
 for(let j=0;j<r[5];j++)t+=32*(plan[j][0]+n*plan[j][1])+plan[j][2]
 return t
}
function prior(group,n,k,p0,K,B){
 let w=2*p0,L=K+w
 check(K>B&&B>=w)
 let v=n+k
 let ids=group.map((r,i)=>[when(r,k),i]).sort((a,b)=>a[0]-b[0])
 let fail=new Set()
 for(let j=1;j<=25;j++){
   let P=O+(14+4*v)*(1-W),Q=P+j*2*w*(1-W),N=v+j*p0,H=0,J=0,c=0,t=0,u=0
   check(lap[v]&&lap[N]&&Z>4*N+100)
   let toggle=z=>{c+=1-2*extraGrid[z];extraGrid[z]^=1}
   let expand=z=>{
     let t=tag(z,K,L,B),d=w*diff[t],a=z+j*w*base[t]
     toggle(a)
     if(d)for(let f=1;f<=j;f++)toggle(a+f*d)
   }
   for(let z of lap[v])expand(z)
   for(let z of lap[N])toggle(z)
   for(let z of lap[v])b[z]=1
   let seq=[],face=[]
   for(let [time,i] of ids){
     check(t<=time)
     while(t<time){check(R(P)<=4*v+100);H=(H+1+2*b[P])&3;b[P]^=1;seq.push(P);P+=D[H];t++}
     check(b[P]==0)
     seq.push(P);face.push(H)
   }
   for(let z of seq)b[z]=0
   for(let z of lap[v])b[z]=0
   for(let z of lap[N])b[z]=1
   let idx=0,F=0;t=0
   for(let [time,i] of ids){
     let r=group[i],at=when(r,k+j*p0)
     check(r[4]==n&&u<=at)
     while(t<time){expand(seq[idx++]);t++}
     let A=seq[idx++]
     while(u<at){check(R(Q)<=4*N+100);toggle(Q);J=(J+1+2*b[Q])&3;b[Q]^=1;Q+=D[J];u++}
     check(face[F++]===J);let a=tag(A,K,L,B)
     check(A===O+r[0]+r[1]*W+k*(r[2]+W*r[3])&&Q===A+j*p0*(r[2]+W*r[3])&&!b[Q])
     if(c||diff[a]||2*base[a]!=r[2]+W*r[3])fail.add(i)
   }
   b.fill(0);extraGrid.fill(0)
 }
 return group.filter((r,i)=>!fail.has(i))
}
return {dualPass,prior}})()
function combine(rays,records,dual,bad){
 let counts=[0,0,0],spans={},hits=0,skipped=[],rows=[],mask=[]
 for(let [i,z] of records){
    let bits=0
    function accept(k,w,method){
       const [p,K,B,tail,t,side,drift]=w
       check([1,2,4,8].includes(p)&&k<p&&k>=0)
       const n=rays[i][4]
       if(method===2&&bad.has([i,k,K,B].join())){skipped.push([i,k,K,B]);return}
       for(let j=k;j<8;j+=p){check(!(bits&(1<<j)));bits|=1<<j}
       rows.push([i,k,p,K,B,tail,t,side,drift,method])
       hits++
    }
    z.forEach((w,k)=>accept(k,w,1))
    for(let [k,w] of dual.get(i)||[])accept(k,w,2)
    if(bits===255){counts[0]++;let name=z.length&&z[0][0]===z.length?'p'+z.length:'two';spans[name]=(spans[name]||0)+1}
    else if(bits)counts[1]++
    else counts[2]++
    mask.push([i,bits])
 }
 return {counts,spans,hits,skipped,rows,mask}
}
function scan(r,i){
 let q=0
 if(travel(r,0,1100000))for(let step of [1,2,4,8]){
   let a=single.pump(320,4*step,64)
   if(a===0){q=step;break}
   if(a===3||a===1||a===2||a===6)break
 }
 return [i,stop,side,drift,q]
}
function prove(rays,records,dual){
 let groups=new Map(),bad=new Set()
 function add(i,k,w,method){
    let [d,K,B]=w
    let key=[method,k,d,K,B,rays[i][4]].join()
    if(!groups.has(key))groups.set(key,[])
    groups.get(key).push(i)
 }
 for(let [i,z] of records){
   z.forEach((w,k)=>add(i,k,w,1))
   for(let [k,w] of dual.get(i)||[])add(i,k,w,2)
 }
 for(let [key,ids] of groups){
    let [method,k,d,K,B,n]=key.split(',').map(Number)
    let test=method===1?single.prior:doubleCut.prior
    let valid=new Set(test(ids.map(i=>rays[i]),n,k,d,K,B))
    for(let i of ids)if(!valid.has(rays[i])){
      check(method===2);bad.add([i,k,K,B].join())
    }
 }
 return combine(rays,records,dual,bad)
}
function solve(rays,indices){
 let records=[],dual=new Map()
 for(let i of indices){
   let r=rays[i],z=single.finish(r,scan(r,i))
   records.push([i,z])
   dual.set(i,doubleCut.dualPass(r,z))
 }
 return prove(rays,records,dual)
}

function tally(rays,result){
 let {counts,spans,hits,mask,rows,skipped}=result
 let phases=0
 for(let [,m] of mask)for(let j=0;j<8;j++)phases+=((m>>j)&1)
 return [counts,spans,hits,skipped.length,phases,rows.reduce((s,r)=>s+r[6],0)]
}
const limitRows={3:[140,132],9:[136,128],35:[128,128],43:[128,128],115:[136,128],124:[141,144]}
const remaining=[3,9,11,20,28,33,35,41,43,51,57,59,60,61,63,74,76,79,80,81,83,89,91,99,100,107,108,115,121,123,124,125,128]
function compare(rays,result,rayFile,limitFile){
 const masks=new Map(result.mask.map(([i,bits])=>[rays[i].slice(0,4).join(),bits]))
 let left=[],raw=0
 for(let [f,x,y,u,v] of rayFile){
    let b=f?(remaining.includes(f)?0:255):masks.get([x,y,u,v].join())
    check(b!==undefined)
    if(b!==255)left.push([f,x,y,u,v,255-b])
    if(f&&remaining.includes(f))raw++
 }
 check(rayFile.length===24933)
 console.log("Original rows still open, including partial rows",left.length,"of which main",raw)
 if(limitFile){
    let bound=0
    for(let f of remaining){
       let row=limitFile.find(q=>q[0]===f),[l,h]=row.slice(-2)
       check(l<=192&&h<=340)
       if(limitRows[f])check(l<=limitRows[f][0]&&h<=limitRows[f][1])
       bound+=l+h-64
    }
    check(raw<=bound&&bound<=13849)
    console.log("Main row upper bound from limits",bound)
 }
 return left
}
function eligible(r){return r[0]&&r[1]&&Math.abs(r[0])!==Math.abs(r[1])}
const rays=enumerate()
const ids=rays.map((_,i)=>i).filter(i=>eligible(rays[i]))
check(ids.length===8688)
setup(260)
const result=solve(rays,ids)
const summary=tally(rays,result)
console.log("Full / partial / no progression, proof types, certificates, skipped, phases, moves",summary)
check(summary[0].join()==="7293,828,567"&&summary[2]===10774&&summary[3]===0&&summary[4]===61295&&summary[5]===2096772736)
if(typeof process!=="undefined"){
 const args=process.argv.slice(2),files=args.filter(a=>!a.startsWith("--"))
 if(args.includes("--log"))for(let r of result.rows)console.log("proof",...r)
 if(args.includes("--open"))for(let [i,bits] of result.mask)if(bits!==255)console.log("intrinsic",i,...rays[i].slice(0,4),255-bits)
 if(files.length){
   const read=f=>require("node:fs").readFileSync(f,"utf8").trim().split(/\r?\n/).slice(1).map(s=>s.trim().split(/\s+/).map(Number))
   const left=compare(rays,result,read(files[0]),files[1]?read(files[1]):null)
   if(args.includes("--open"))for(let r of left)console.log("original",...r)
 }
}

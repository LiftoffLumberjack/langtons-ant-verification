'use strict'
// Replays the rectangular certificates. Node.js, no dependencies.
const check=b=>{if(!b)throw Error("failed assertion")};
const marks=[[-3,-2],[-4,-2],[-5,-1],[-3,1],[-9,-6],[-8,-7],[-7,-8],[-6,-7],[-6,-6],[4,1],[0,6]]
const plan=[[2,1,108],[1,1,181],[7,2,69],[6,2,181],[2,1,44],[3,1,181],[3,1,44],[3,1,69],[7,2,181],[8,2,69],[2,1,108],[4,1,69]];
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
function exact(r,k,limit){
 sample(r,k);start=p;hd=h;size=0
 for(let j=0;j<count;j++){let z=changed[j];if(b[z]){seed[size++]=z;b[z]=0}}
 check(size<seed.length)
 let top=0
 for(let i=0;i<size;i++){let z=seed[i];b[z]=1;top=Math.max(top,R(z))}
 side=drift=0
 let t=0
 for(;t<=limit;t++){
   path[t]=p
   check(R(p)<Z-8)
   if(t===limit&&D[h]===path[t-104]-path[t-105]){
    let d=p-path[t-104],a=X(O+d),b0=Y(O+d)
    if(Math.abs(a)===2&&Math.abs(b0)===2){
     for(let s of [a/2,W*(b0/2)]){
      top=0;for(let z=0;z<size;z++)top=Math.max(top,U(seed[z],s))
      low=Z
      for(let j=t-104;j<t;j++)low=Math.min(low,U(path[j],s))
      if(low<=top)continue
      let pass=true
      for(let j=t-104;j<t;j++)b[path[j]]^=2
      for(let j=t-104;j<t&&pass;j++){
       for(let z=path[j];R(z)<Z-6;z+=d)if((b[z]^(b[z]>>1)^b[z+d])&1){pass=false;break}
      }
      for(let j=t-104;j<t;j++)b[path[j]]^=2
      if(pass){side=s;drift=d;stop=t;if(!validPath())break;side=0}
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
let extraGrid=new Uint8Array(W*W)
function when(r,k){
 let n=r[4]+k,t=32*(r[6]+k*r[7])+r[8]
 for(let j=0;j<r[5];j++)t+=32*(plan[j][0]+n*plan[j][1])+plan[j][2]
 return t
}

function family(f){
 let label=0
 for(let j=0;j<12;j++)for(let s of [-1,1]){
   let b=plan[j][1],v=+(b===2||s<0)
   if(b===1&&s!==(j%2?1:-1))continue
   for(let m of [0,1,2,10,11,12,15,21])if(++label===f)return [j,s,m,v]
 }
 throw Error("bad family")
}
function makeRay(f,l,h){
 let [j,s,m,v]=family(f),n=l+h,c=v*n+s*l
 let r=[0,0,0,0,n,j,c,v,m]
 for(let i=0;i<2;i++){
   let t=when(r,i)
   p=O+(14+4*(n+i))*(1-W)
   loadLap0(n+i);run(t)
   check(b[p]===0)
   if(i===0){r[0]=X(p);r[1]=Y(p)}
   else{r[2]=X(p)-r[0];r[3]=Y(p)-r[1]}
   for(let k=0;k<count;k++)b[changed[k]]=0
 }
 return r
}
function loadLap0(n){
 h=0;const A=lap[n];count=A.length;changed.set(A)
 for(let i=0;i<count;i++)b[A[i]]=1
}
const va=new Int32Array(81),vb=new Int32Array(81),effect=new Int32Array(81),src=new Int32Array(81),sx=new Int32Array(81),sy=new Int32Array(81)
for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++){
 let t=40+9*i+j,A=Math.abs(i),B=Math.abs(j)
 va[t]=Math.sign(i)*(A>=2)+W*Math.sign(j)*(B>=2)
 vb[t]=Math.sign(i)*(A===4)+W*Math.sign(j)*(B===4)
 sx[t]=i%2;sy[t]=j%2;effect[t]=sx[t]+W*sy[t]
 src[t]=A%2&&B%2&&A!==B?-1:A%2?A:B%2?B:0
}
let C,E,F,width
function label(z){
 let x=X(z),y=Y(z),a=Math.abs(x),b=Math.abs(y)
 if(Math.abs(a-b)<=F)b=a
 let r=(a>=C)+(a>=C+width)+(a>=E)+(a>=E+width)
 let s=(b>=C)+(b>=C+width)+(b>=E)+(b>=E+width)
 return 40+9*Math.sign(x)*r+Math.sign(y)*s
}
function validPath(){
 let left=[],right=[],active=-1,a=label(start),last=label(path[stop])
 if(src[a]||src[last]||U(O+va[last],side)!==1||(E!==10000&&U(O+vb[last],side)!==1))return 1
 for(let t=1;t<=stop;t++){
    let z=path[t-1],q=path[t],d=label(q)
    if(src[d]<0||d!==last&&(t>=stop-104||U(q,side)>=low))return 2
    if(a===d)continue
    if(!!src[a]===!!src[d])return 3
    let u=src[a]?a:d,f=u===a?d:a,one=src[u]===1
    if((one?vb[u]-vb[f]:va[u]-va[f])!==0)return 4
    let e=one?va[f]-va[u]:vb[f]-vb[u]
    if(e&&e!==effect[u])return 5
    let level=(one?C:E)+(e?width:0),x=sx[u],y=sy[u]
    let j=x?x*X(z):y*Y(z),k=x?x*X(q):y*Y(q)
    if(Math.min(j,k)!==level-1||Math.max(j,k)!==level)return 6
    if(active!==u){
      if(left.length!==right.length)return 7
      left.length=right.length=0;active=u
    }
    let record=[X(z)-level*x,Y(z)-level*y,q-z].join(',')
    let l=e?right:left,r=e?left:right
    if(l.length<r.length&&record!==r[l.length])return 8
    l.push(record);a=d
 }
 return left.length===right.length?0:9
}
function contact(group,p0){
 let n=group[0].r[4]
 let sorted=group.slice().sort((a,b)=>when(a.r,0)-when(b.r,0))
 check(C>F&&F>=width&&E-C>=F+width&&width===4*p0)
 for(let i=0;i<10;i++)for(let j=0;j<(E===10000?1:10);j++){
   let N=n+p0*(i+j),P=O+(14+4*n)*(1-W),Q=O+(14+4*N)*(1-W)
   let c=0,t=0,u=0,H=0,J=0
   let flip=z=>{c+=1-2*extraGrid[z];extraGrid[z]^=1}
   let expand=z=>{
     let d=label(z)
     check(src[d]>=0)
     let a=z+width*(i*va[d]+j*vb[d]),e=width*effect[d],n=src[d]===1?i:src[d]===3?j:0
     for(let v=0;v<=n;v++)flip(a+v*e)
   }
   for(let z of lap[n]){check(src[label(z)]>=0);expand(z)}
   for(let z of lap[N])flip(z)
   for(let z of lap[n])b[z]=1
   let records=[]
   for(let {r} of sorted){
      check(r[4]===n)
      let at=when(r,0)
      while(t<at){check(R(P)<512);H=(H+1+2*b[P])&3;b[P]^=1;records.push(P);P+=D[H];t++}
      check(!b[P]);records.push(P,H)
   }
   for(let z of records)if(z>3)b[z]=0
   for(let z of lap[n])b[z]=0
   for(let z of lap[N])b[z]=1
   let idx=0;t=0
   for(let {r,f} of sorted){
     let time=when(r,0)
     while(t<time){check(src[label(records[idx])]>=0);expand(records[idx++]);t++}
     let z=records[idx++],h0=records[idx++],d=label(z)
     let [row,s]=family(f)
     let at=when(r,p0*(i+j))+32*s*p0*i
     check(u<=at)
     while(u<at){check(R(Q)<1024);flip(Q);J=(J+1+2*b[Q])&3;b[Q]^=1;Q+=D[J];u++}
     check(!src[d]&&!b[Q]&&h0===J&&Q===z+width*(i*va[d]+j*vb[d])&&!c)
   }
   b.fill(0,O-1025*W,O+1025*W);extraGrid.fill(0,O-1025*W,O+1025*W)
 }
 return true
}
function main2(e,additions){
 let g={}
 for(let [key,stops] of Object.entries(e)){
  let f=+key
  for(let i=0;i<4;i++){
    let l=32+(i>>1),h=32+(i%2)
    let alt=f===18||f===26||([12,15,73].includes(f)&&l===h)||(f===13&&l!==h)
    let k=[l,h,alt?80:64,alt?176:192,alt?60:48].join(" ")
    ;(g[k]??=[]).push([f,stops[i]])
  }
 }
 for(let [f,v,stops] of additions){
  for(let i=0;i<4;i++){
    let l=v+(i>>1),h=v+i%2
    let k=[l,h,...(f===75?(l===h?[80,176,60]:[88,176,64]):[112,272,96])].join(" ")
    ;(g[k]??=[]).push([f,stops[i]])
  }
 }
 for(let [key,items] of Object.entries(g)){
   let [l,h,c,d,B]=key.split(" ").map(Number)
   C=c;E=d;F=B;width=8
   let group=items.map(([f,t])=>({f,t,r:makeRay(f,l,h)}))
   for(let {r,t,f} of group)check(exact(r,0,t))
   contact(group,2)
 }
 return Object.keys(e).length+additions.length
}
const groups=[[64,192,48,"1/5120 2/23424 6/6528 8/25984 10/23552 14/21696 16/26112 19/83648 21/110720 22/11584 23/51840 27/79552 29/106624 30/10560 31/48000 34/25280 37/125184 38/19968 40/27840 42/29376 45/125440 46/27392 48/31936 49/25984 50/23360 52/21696 53/57920 54/6656 55/21888 56/25920 66/23360 68/21696 69/57984 70/6592 71/21888 72/25920 77/122176 82/25408 86/19968 88/27968 90/29504 94/27392 96/32064 98/114944 101/152064 102/11520 103/52288 106/122880 109/150016 110/10496 111/48448 113/5120 114/23616 117/81024 118/6528 120/26176 126/6464 127/44160"],[80,176,48,"36/88576 39/88832 44/88832 47/89088 97/75200 105/72384"],[80,192,60,"4/63808 5/100352 7/64000 65/47360 67/87360 116/109696 119/102016"],[80,176,60,"17/46080 25/43264 84/60160 85/96704 87/60224 92/60416 93/96960 95/60480"]]
const doubles={"12":[44736,64320,64320,45504],"13":[100096,81984,81920,102336],"15":[45056,64576,64576,45760],"18":[106880,108224,108160,109504],"26":[116864,118208,118464,119808],"58":[32256,32576,32640,33088],"62":[30400,30656,30720,31168],"64":[34816,35136,35200,35648],"73":[28224,47488,47488,28672],"78":[13120,13568,13568,13440],"104":[109696,111040,111040,112320],"112":[126720,128064,128640,129984],"122":[59776,113216,113472,61376]}
const additions=[[75,32,[155776,190336,190272,159104]]]
function supplement(records,tailOnly=false){
 width=8;C=80;E=tailOnly?10000:224;F=60
 for(let j=0;j<records[0][1].length;j++){
   let l=tailOnly?32+j%2:32+(j>>1)
   let h=tailOnly?32+(j>>1):52+j%2
   let group=records.map(([f,list])=>({f,t:list[j],r:makeRay(f,l,h)}))
   for(let {f,r,t} of group)check(exact(r,0,t))
   contact(group,2)
 }
}
let s=Date.now();setup(140);let out=[]
for(let [c,d,B,str] of groups){
 C=c;E=d;F=B;width=4
 let group=str.split(' ').map(item=>{let [f,t]=item.split('/').map(Number);return {f,t,r:makeRay(f,32,32)}})
 contact(group,1);for(let {f,t,r} of group){
    let ok=exact(r,0,t)
    check(ok);out.push(f)
 }

}
check(out.length===79)
check(main2(doubles,additions)===14)
supplement([[24,[119488,120448,120320,121216]],[32,[136512,137472,137856,138816]]])
supplement([[24,[98048,98816,98944,99776,100160,100992,101120,101888,102336,103168,103232,104064,104448,105280,105408,106176,106624,107456,107520,108352,108800,109568,109696,110464,110912,111744,111808,112640,113088,113856,113984,114816,115200,116032,116160,116928,117376,118144,118272,119104]],[32,[115072,116416,115968,117312,117184,118528,118144,119488,119360,120704,120256,121600,121472,122816,122432,123776,123648,124992,124544,125888,125824,127168,126720,128064,127936,129280,128832,130176,130112,131456,131008,132352,132224,133568,133184,134464,134400,135744,135296,136640]]],true)
let all=out.concat(24,32,Object.keys(doubles).map(Number),additions.filter(v=>v[1]===32).map(v=>v[0]))
check(all.length===95&&new Set(all).size===95)
console.log("Complete families",all.length,all.sort((a,b)=>a-b).join(" "))
let rest=Array.from({length:128},(_,i)=>i+1).filter(i=>!all.includes(i))
console.log("Families still requiring boundaries",rest.join(" "))

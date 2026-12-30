// Optional Node.js check. Simulate every frame, without requiring a browser.
// MIT, Payden Miller, 2026.
const assert=require('node:assert/strict'), fs=require('node:fs'), vm=require('node:vm');
const code=fs.readFileSync(__dirname+'/Ant-667-Viewer.html','utf8').split('<script>')[1].split('</script>')[0];
const elements={},canvas=new Proxy({},{get(){return ()=>{}}});
const buttons=[-2,-1,0,1,667].map(t=>({dataset:{t},setAttribute(){}}));
elements.milestone=buttons[4];
const document={
  querySelectorAll:()=>buttons,
  getElementById:id=>elements[id]??={value:0,getContext:()=>canvas,setAttribute(){}}
};
const api=vm.runInNewContext(code+'\n;({choose,render,simulate,lo,hi,cases,walks:()=>walks})',{document,Uint8Array,Math});
const {choose,render,simulate,lo,hi,cases}=api;
const pts=[[-13,-403,2],[-13,-347,2],[-11,-378,3],[-13,-282,3]];
for(let i=0;i<4;i++){
  choose(i);
  for(let t=lo;t<=hi;t++)render(t);
  for(let t of [0,-1,-2,0,1,667,875,-12])render(t);
  for(const b of buttons)b.onclick();
  render(0);
  for(const w of api.walks()){
    const p=w.jump(0);
    assert.deepEqual([p.x,p.y,p.d],pts[i]);
    for(let t=Math.max(lo,w.onset-w.start);t<=hi-104;t++){
      const a=w.jump(t),b=w.jump(t+104);
      assert.deepEqual([b.x,b.y,b.d],[a.x-2,a.y-2,a.d]);
    }
  }
}
console.log('PASS 3552 viewer frames and non-sequential jumps (drawing calls stubbed)');
const rows=fs.readFileSync(__dirname+'/Other.csv','utf8').trim().split(/\r?\n/).slice(1);
let count=0;
for(const line of rows){
  const [b,e,m,c,t,i,j,x,y,h]=line.split(',').map(Number);
  const exterior=simulate([b,e,c+t+j,c+t]);
  for(let l=30;l<=m-29;l+=4){
    const A=256*m*m+3064*m+32*l+8729+3602*l+3774*(m-l)+149006;
    const inner=simulate([l,m-l,A+i,A]);
    const p=inner.jump(-1),q=exterior.jump(-1);
    assert(p.k===q.k && p.d!==q.d && p.b!==q.b);
    const z=inner.jump(0);
    assert.deepEqual([z.x,z.y,z.d],[x,y,h]);
    let J=0;
    for(let s=0;s<=hi;s++){
      const a=inner.jump(s),b=exterior.jump(s);
      assert(a.k===b.k && a.d===b.d && a.b===b.b);
      if(s<104)J+=a.x-a.y;
    }
    assert.equal(J,2814+416*m);
    count++;
  }
}
assert.equal(count,18);
console.log('PASS direct simulation from zero of all 18 exceptional pairings, including all 7 cross-row pairs');

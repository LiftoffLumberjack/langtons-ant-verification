// Optional numerical and rendering-logic smoke test with Node, no external packages.
const fs=require('fs'),vm=require('vm'),assert=require('assert');
const code=fs.readFileSync('Ant-Same-Time.html','utf8').split('<script>')[1].split('</script>')[0];
const elements={};
const doc={getElementById(id){return elements[id]??={valueAsNumber:id==='n'?21:0}}};
const context=vm.createContext({document:doc,setInterval,clearInterval});
vm.runInContext(code,context);
const hist=vm.runInContext('hist',context);
const pos=p=>[p.x,p.y,p.d];
for(const [i,pattern] of ['RRRRLLLL','RLLLLRRR','LLLRRRRL'].entries()){
 const l=hist[i];assert.equal(l.length,17);
 assert.equal(l.slice(0,8).map(p=>p.b?'L':'R').join(''),pattern);
 assert.deepEqual(pos(l[8]),[33,84,3]);
 for(let k=0;k<=16;k++){
  context.seek(k);
  assert(!/NaN|undefined/.test(elements['grid'+i].innerHTML));
  if(k>=8){
   assert.deepEqual(pos(l[k]),pos(hist[0][k]));
   const c=l[k].cells,b=hist[0][k].cells;
   const delta=[...new Set([...b,...c])].filter(p=>b.has(p)!==c.has(p)).sort();
   assert.deepEqual(delta,[[],['33,83','34,83','34,84'],['34,83','35,83','35,84']][i]);
  }
 }
}
elements.jump.onclick();assert.equal(elements.scrub.value,8);
elements.prev.onclick();assert.equal(elements.scrub.value,7);
elements.next.onclick();assert.equal(elements.scrub.value,8);
elements.reset.onclick();assert.equal(elements.scrub.value,0);
assert.equal(elements.cut.textContent,'327,537');assert.equal(elements.count.textContent,'1,012');
elements.n.valueAsNumber=0;context.compute();assert.equal(elements.cut.textContent,'55,209');assert.equal(elements.count.textContent,'4');
console.log('PASS. Turn words, 51 board frames, reunion, residual colors and level calculations.')

// Execute the actual embedded page logic using a lightweight DOM test double.
const assert=require('assert'),fs=require('fs');
const html=fs.readFileSync(__dirname+'/Ant-Multiple-Reunions.html','utf8');
const code=html.split('<script>')[1].split('</script>')[0];
class Element{
 constructor(){this.children=[]}
 add(x){this.children.push(x)}
 appendChild(x){this.children.push(x)}
 replaceChildren(){this.children=[]}
 setAttribute(k,v){this[k]=v}
}
class Option{constructor(name,value){this.name=name;this.value=value}}
const ids={};
const document={getElementById:id=>(ids[id]??=new Element()),createElement:()=>new Element()};
eval(code + `
assert.equal(samples.length,59);
assert.equal(now,8380);
assert.equal(links.length,6);
assert.equal($('preset').children.length,59);
assert.equal($('map').innerHTML.includes('ABD'),true);
display(590);assert.equal(byPose(s.early[590])[0].length,4);
$('next').onclick();assert.equal(now,1863);$('prev').onclick();assert.equal(now,590);
let count=0;
for(let i=0;i<samples.length;i++){
 selectGroup(i);
 assert.equal(tiles.length,104);
 assert.equal(steps.length,s.c.length*(s.c.length-1)/2);
 assert(links.every(v=>v.hits.length>0));
 assert.equal(peak.filter(v=>v===s.c.length).length,s.f);
 assert.equal($('map').innerHTML.includes('NaN'),false);
 assert.equal($('map').innerHTML.includes('undefined'),false);
 for(let b of steps)b.onclick();
 for(let [t,b] of choices){b.onclick();assert.equal(now,t)}
 for(let k=0;k<104;k++){
  tiles[k].onclick();assert.equal(now,s.a+k);
  assert.equal(tiles[k]['aria-pressed'],'true');
  assert.equal($('map').innerHTML.includes('NaN'),false);
  count++;
 }
}
$('reset').onclick();assert.equal(now,8380);
assert.deepEqual(links.map(p=>p.hits.length),[1,1,1,2,17,4]);
assert.equal(samples.filter(g=>g.tag==='Triple'&&g.f===0).length,46);
console.log('Passed',samples.length,'groups and',count,'offset selections, all pair controls and quartet landmarks.');
`);

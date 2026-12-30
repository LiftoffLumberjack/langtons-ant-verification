const fs=require('fs'), assert=require('assert');
const html=fs.readFileSync('Ant-One-Black-Explorer.html','utf8');
const source=html.split('<script>')[1].split('</script>')[0];
class Fake {
 constructor(){this.children=[]}
 setAttribute(n,v){ this[n]=v }
 add(z){ this.children.push(z) }
 appendChild(z){ this.children.push(z) }
 focus(){}
}
class Option{constructor(text,value){this.text=text;this.value=value}}
const nodes={};
const document={getElementById:id=>nodes[id]??=new Fake(),createElement:()=>new Fake()};
eval(source + `
for(let i=0;i<examples.length;i++){
 choose(i);
 console.log(i,examples[i][0],current.hits.length,current.start,current.common,current.lag,byId('title').textContent);
 if(i>=16)assert.equal(current.hits.length,parseInt(examples[i][0],10));
 if(i<7)assert.equal(current.hits.length,17);
 if(i===7)assert.equal(current.hits.length,104);
 if(i===8)assert.equal(current.hits.length,14);
 if(i===9)assert.equal(current.hits.length,7);
 if(current.drift)for(let j=0;j<104;j++){
  buttons[j].onclick();
  assert.equal(buttons[j]['aria-pressed'],'true');
  assert.equal(buttons[j].className==='hit',current.hits.includes(j));
  if(current.hits.length)byId('jump').onclick();
 }
}
let raysChecked=0;
for(const [id,x,y,t,a,u,v,p,b,g,da,db,dg] of rows){
 if(!id.startsWith('R'))continue;
 const K=10n**80n+1n,X=BigInt(x)-2n*K,Y=BigInt(y)-2n*K;
 let r=seed(X,Y);
 assert.equal(r.id,id);assert.equal(r.k,K);
 assert.equal(r.b,BigInt(b)+K*BigInt(db));assert.equal(r.g,BigInt(g)+K*BigInt(dg));
 raysChecked++;
}
assert.equal(raysChecked,22);
let count=0;
if(fs.existsSync('rare.csv')){
 for(const line of fs.readFileSync('rare.csv','utf8').trim().split(/\\r?\\n/).slice(1)){
  const [f,...z]=line.split(',').map(BigInt);
  assert.equal(BigInt(pair(...z).hits.length),f);count++;
 }
}
assert.equal(count,159);
console.log('Verified rare.csv pairs',count);
`);

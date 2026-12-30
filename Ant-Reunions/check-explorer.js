const assert=require('assert');
const code=require('fs').readFileSync('Ant-Reunions.html','utf8').split('<script>')[1].split('</script>')[0];
class Element{
  constructor(){this.selectedIndex=0;this.children=[];this.attrs={};}
  querySelectorAll(){return []}
  setAttribute(k,v){this.attrs[k]=v}
  appendChild(el){this.children.push(el)}
  replaceChildren(){this.children=[]}
}
const elements={}, document={createElement:()=>new Element(),getElementById:id=>(elements[id]??=new Element())};
eval(code+`
assert.equal(word.length,104);
const expected=[[8,17,23,31,37,41,49,53,59,64,68,74,84,92],[8,17,23,31,37,41,49,53,59,64,68,74,84,92],[20,21],[72],[14,15,16,17,18,58,59,80,88]];
for(let i=0;i<5;i++){
  $('pair').onchange({target:{selectedIndex:i}});
  assert.deepStrictEqual(run.hits,expected[i]);
  assert.equal(cells.length,104);
  assert.equal(offset,run.hits[0]);
  for(const x of run.hits.slice(1).concat(run.hits[0])){
    $('nextHit').onclick();assert.equal(offset,x);
  }
  for(let j=0;j<104;j++){
    cells[j].onclick(); assert.equal(offset,j);
    assert.equal($('status').textContent==='Exact meeting',expected[i].includes(j));
    assert.equal($('clock').textContent,comma(run.start+j));
    assert(!$('board').innerHTML.includes('NaN')&&!$('arrows').innerHTML.includes('NaN'));
    $('slider').oninput({target:{value:String(j)}});assert.equal(offset,j);
    $('next').onclick();assert.equal(offset,Math.min(103,j+1));
    $('prev').onclick();assert.equal(offset,Math.min(102,j));
  }
  console.log(i,run.start,run.hits.join(', '),run.a[run.hits[0]]);
}
`);

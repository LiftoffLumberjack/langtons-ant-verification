"""Regenerate the offline calculator from its two checked input tables."""
from pathlib import Path
import csv,json,sys
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
fields='id x y contact A u v p B G dA dB dG'.split()
seeds=[]
with (base/'seeds.csv').open() as src:
    for r in csv.DictReader(src):
        dx,dy,u,v,dt,db,dg=(int(r[k]) for k in 'dX dY u v dA dB dG'.split())
        assert dx%u==0 and db==dy-(dx//u)*v and dg==dt-104*(dx//u)
        seeds.append([r['id']]+[int(r[k] or 0) for k in fields[1:]])
with (base/'words.csv').open() as src:
    words={r['u']+','+r['v']:r['W'] for r in csv.DictReader(src)}
assert len(seeds)==1839 and seeds[0][0]=='U' and len(words)==4
def encode(x):
    return json.dumps(x,separators=(',',':'))
template=r'''<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>One black square · Langton’s ant reunion explorer</title>
<style>
*{box-sizing:border-box}
:root{--bg:#f3f1e9;--paper:#fffeF9;--ink:#122f37;--quiet:#49636a;--line:#d2dedb;--green:#146650;--gold:#ffd470;--soft:#e9efee;--a:#12548b;--b:#a94127}
body{margin:0;background:var(--bg);color:var(--ink);font:16px/1.48 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;font-variant-numeric:tabular-nums}
main{max-width:1090px;margin:0 auto;padding:32px 24px}
h1,h2,p,dl,dd{margin:0}h1{font:normal clamp(2.3rem,5vw,3.45rem)/1.2 Georgia,serif;letter-spacing:-.04em;margin:4px 0 10px}
h2{font-size:1.13rem;letter-spacing:-.015em}
.eyebrow,dt,.cap{text-transform:uppercase;font-size:.72rem;font-weight:700;letter-spacing:.11em;color:var(--quiet)}
.eyebrow{color:var(--green)}
header p{max-width:790px}
input,button,select{font:inherit;color:inherit;border:1px solid #a6b6b6;border-radius:8px;background:#fffefa;padding:8px 11px;min-width:0}
select,input{width:100%;margin-top:3px}
input{font-family:ui-monospace,monospace;background:white}
button,select{cursor:pointer}
button{font-weight:600}
button:hover{filter:brightness(.94)}
:focus-visible{outline:3px solid #0282ac;outline-offset:2px}
.app{display:grid;grid-template-columns:minmax(230px,.66fr) minmax(0,1.52fr);gap:18px;margin:22px 0}
section,form,article{background:var(--paper);padding:20px;border-radius:16px;border:1px solid var(--line);min-width:0}
label{font-size:.9rem;font-weight:600;display:block}input,select{font-weight:400}select{font-size:.94rem}
fieldset{padding:0;border:0;margin:21px 0;min-width:0}
legend{font-weight:650;padding:0;margin-bottom:5px}
.axes,.twins{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}
.axes label{font-size:.81rem;color:var(--quiet)}
.axes input{font-size:1rem;color:var(--ink)}
.a{color:var(--a)}.b{color:var(--b)}
#go{background:var(--green);color:white;border-color:transparent;width:100%}
.note,footer{font-size:.86rem;color:var(--quiet)}
form .note{margin-top:14px}#error{color:#a2240d;margin-top:10px;font-size:.9rem}
#answer{background:var(--ink);border-radius:12px;padding:19px 22px;color:white;display:grid;grid-template-columns:auto 1fr;align-items:center;gap:20px}
#answer .cap{color:#bedbd0;font-size:.68rem}
#answer p{font-size:.94rem;color:#dfebea;margin-top:3px}
#number{font:normal 3.1rem/1 Georgia,serif;color:var(--gold);white-space:nowrap}
#number small{font:normal 1.18rem/1.1 -apple-system,BlinkMacSystemFont,"Segoe UI",sans-serif;color:#d5e3e4}
#percent{font-size:.85rem;margin-top:6px;color:#d5e3e4}
#title{font-size:1.22rem}
.flex{display:flex;justify-content:space-between;gap:12px;align-items:center;flex-wrap:wrap}
#window{margin-top:18px}
#about{margin:5px 0 12px}
#grid{display:grid;grid-template-columns:repeat(13,minmax(0,1fr));gap:4px;margin-bottom:14px}
#grid button{height:32px;border-radius:5px;font-size:.83rem;line-height:1;padding:0;border:1px solid transparent;background:var(--soft);font-weight:500}
#grid button.hit,.swatch{background:var(--gold);border-color:#d7a443;font-weight:680}
.swatch{display:inline-block;width:.9em;height:.9em;border-radius:3px;border:1px solid #d7a443;vertical-align:-1px;margin-right:5px}
#grid button[aria-pressed="true"]{outline:2px solid var(--ink);outline-offset:0;box-shadow:inset 0 0 0 2px var(--paper)}
#grid button:hover{border-color:var(--ink)}
#inspector{border-top:1px solid var(--line);padding-top:12px}
#inspectTitle{font-weight:bold}
#inspectText{font-size:.9rem;margin-top:7px}
#jump{font-size:.8rem;white-space:nowrap;padding:6px 10px}
#aside{margin-top:18px;padding:14px;background:var(--soft);border-radius:10px}
#aside p{margin-top:6px}
.twins{gap:18px}
article h2{margin-bottom:8px}
dd,p,h2{overflow-wrap:anywhere}
dl{display:grid;grid-template-columns:auto minmax(0,1fr);column-gap:12px;row-gap:7px;align-items:baseline}
dt{letter-spacing:.015em;text-transform:none;font-size:.86rem}dd{text-align:right;font-size:.92rem}
footer{margin-top:15px}
details{margin:12px 0}summary{font-weight:600;cursor:pointer}details p{margin-top:7px}
[hidden]{display:none!important}
@media(max-width:785px){
main{max-width:650px;padding:17px 14px}.app{grid-template-columns:minmax(0,1fr);gap:12px;margin:16px 0}
form{display:grid;grid-template-columns:1fr 1fr;gap:10px}form>*{grid-column:1 / -1}fieldset{grid-column:auto;margin:2px 0}
form .note{margin:0}.twins{gap:12px;grid-template-columns:minmax(0,1fr)}
}
@media(max-width:515px){
body{font-size:15px}main{padding:13px 10px}
section,form,article{padding:12px;border-radius:12px}
#answer{grid-template-columns:minmax(0,1fr);gap:5px;padding:14px}
#answer>div:first-child{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
#number{font-size:2.25rem}#percent{margin:0}
#answer .cap{max-width:75px}
#grid{gap:3px}#grid button{font-size:.68rem;height:29px}
.axes{gap:6px}input{padding:7px 5px}
#title{font-size:1.05rem}#answer p{font-size:.89rem}
}
</style></head>
<body><main>
<header><p class="eyebrow">Langton’s ant &nbsp; / &nbsp; Single-square starts</p>
<h1>How often do two ants meet?</h1>
<p>Each ant starts at the origin facing north on its own white grid. Choose one black square per grid. A meeting counts when both ants occupy the same square facing the same way after the same number of moves.</p>
<p style="margin-top:10px"><b>In each sufficiently late block of 104 moves, the only possible counts are 0 through 17, or all 104.</b> Just seven pairs of distinct starts attain 17.</p></header>
<div class="app">
<form id="form" novalidate>
<label>Explore an example<select id="preset"></select></label>
<fieldset><legend class="a">Board A</legend><div class="axes">
<label>x · east<input id="ax" type="text" aria-label="Board A x"></label><label>y · north<input id="ay" type="text" aria-label="Board A y"></label></div></fieldset>
<fieldset><legend class="b">Board B</legend><div class="axes">
<label>x · east<input id="bx" type="text" aria-label="Board B x"></label><label>y · north<input id="by" type="text" aria-label="Board B y"></label></div></fieldset>
<button type="submit" id="go">Compare boards</button>
<p id="error" role="alert" hidden></p>
<p class="note">Use integers. Negative x is west and negative y is south. The origin is allowed. Each comparison uses exact integer arithmetic.</p>
</form>
<section>
<div id="answer" aria-live="polite"><div><div class="cap">Late matches</div><div id="number"><span id="n"></span><small> / 104</small></div><div id="percent"></div></div>
<div><h2 id="title"></h2><p id="explain"></p></div></div>
<div id="window">
<div class="flex"><h2>One highway period</h2><span class="note"><i class="swatch"></i>Matching pose</span></div>
<p id="about" class="note"></p>
<div id="grid" role="group" aria-label="Offsets from the later highway onset"></div>
<div id="inspector"><div class="flex"><span id="inspectTitle"></span><button id="jump">Next match →</button></div>
<div id="inspectText" aria-live="polite"></div></div></div>
<div id="aside" hidden><h2>Why zero in the long run?</h2><p>Each ant repeats its route every 104 moves, displaced by the vector shown below. When the vectors differ, each offset can yield at most one meeting. Any early meetings eventually stop.</p></div>
</section></div>
<div class="twins" id="cards"><article id="A"></article><article id="B"></article></div>
<footer><details><summary>What the numbers mean</summary>
<p>Each grid has a 104-move highway. Onset is the first time its repeating part begins. The anchor is the canonical square of that highway’s repeated heading sequence. The clock G is its formal reference time, which may precede onset. Equal drift and equal anchor mean the same route up to a clock shift. Equal clocks on a shared route mean permanent synchronization once both highways begin.</p>
<p>The calculation uses the first 1,816 visited squares of the blank run, 22 repeating rays and one rule for squares the blank ant never reads. On ray R72 each extra step down the ray adds a reverse block to the walk. Cells outside the visited region leave the entire blank walk unchanged.</p>
</details>
<p>Payden Miller · Independent researcher &nbsp; / &nbsp; Built with OpenAI Codex. All data are embedded from seeds.csv and words.csv. Works offline.</p></footer>
</main>
<script>
'use strict';
const rows = __SEEDS__;
const words = __WORDS__;
const byId=id=>document.getElementById(id);
const num=x=>x.toLocaleString('en-US').replace('-','−');
const xy=(x,y)=>'('+num(x)+', '+num(y)+')';
const directions={N:'north',E:'east',S:'south',W:'west'};
const dict=new Map(),rays=[];
const paths={};
for(const [drift,word] of Object.entries(words)){
 let x=0n,y=0n;
 paths[drift]=Array.from(word,(h,i)=>{
  if(i>0){x+=BigInt((h==='E')-(h==='W'));y+=BigInt((h==='N')-(h==='S'))}
  return [x,y,h]
 });
}
function parseRows(){
 return rows.map(row=>{
 const [id,...values]=row;
 const [x,y,t,A,u,v,p,b,g,da,db,dg]=values.map(BigInt);
 const record={id,x,y,t,A,u,v,p,b,g,da,db,dg,key:u+','+v};
 if(id[0]==='P')dict.set(x+','+y,record);
 if(id[0]==='R')rays.push(record);
 return record;
 });
}
const blank=parseRows()[0];
function seed(x,y){
 let r=dict.get(x+','+y),k=0n;
 if(!r){
  r=rays.find(q=>q.x-x===q.y-y&&q.x>=x&&(q.x-x)%2n===0n);
  if(r) k=(r.x-x)/2n; else r=blank;
 }
 return {...r,x,y,k,t:r.t+104n*k,A:r.A+r.da*k,b:r.b+r.db*k,g:r.g+r.dg*k};
}
function pose(z,t){
 const a=t-z.g,i=((a%104n)+104n)%104n,k=(a-i)/104n;
 const [x,y,h]=paths[z.key][Number(i)];
 return [z.p+x+z.u*k,z.b+y+z.v*k,h];
}
function pair(x,y,z,w){
 const a=seed(x,y),b=seed(z,w);
 const start=a.A>b.A?a.A:b.A, hits=[],entries=[];
 const same=x===z&&y===w, drift=a.key===b.key, common=drift&&a.p===b.p&&a.b===b.b;
 const lag=a.g-b.g;
 if(drift)for(let i=0;i<104;i++){
  const t=start+BigInt(i),p=pose(a,t),q=pose(b,t);
  const match=p.every((v,j)=>v===q[j]);
  if(match)hits.push(i);
  entries.push({t,p,q,match});
 }
 return {a,b,start,hits,entries,same,drift,common,lag};
}
const examples=[
 ['17 · First pair',[3,1,2,4]],
 ['17 · Second pair',[-25,-3,6,-7]],
 ['17 · Third pair',[-10,9,-5,17]],
 ['17 · Fourth pair',[-6,1,11,4]],
 ['17 · Fifth pair',[-1,4,4,10]],
 ['17 · Sixth pair',[9,-7,17,-11]],
 ['17 · Seventh pair',[13,-2,27,-16]],
 ['104 · Synchronized',[1,-5,3,-6]],
 ['14 · Different paths',[1,4,2,1]],
 ['7 · Short example',[-1,-1,1,0]],
 ['Same route · On a ray',[-57,-31,-2000057,-2000031]],
 ['Reverse block · R72',[-57,-38,-2000057,-2000038]],
 ['Never read',[100,100,102,101]],
 ['Different drifts',[0,0,1,0]],
 ['Same starting square',[3,1,3,1]],
 ['Shared route · Lag of 100',[-57,-31,-58,-31]],
 ['104 · Two-member class at k = 1,000,000',[-2000058,-2000035,-2000057,-2000033]],
 ['1 · Separate paths',[-2, 1, 0, 2]],
 ['2 · Separate paths',[-4, 5, -2, -1]],
 ['3 · Separate paths',[2, 1, -3, 3]],
 ['4 · Separate paths',[-2, 0, 0, 6]],
 ['5 · Separate paths',[-2, 4, 2, 7]],
 ['6 · Separate paths',[5, -2, -3, 3]],
 ['8 · Separate paths',[8, 5, 0, -4]],
 ['9 · Separate paths',[-3, 4, -6, -6]],
 ['10 · Separate paths',[-3, 4, 7, -4]],
 ['11 · Separate paths',[0, -1, 0, 0]],
 ['12 · Separate paths',[-10, 1, -11, 9]],
 ['13 · Separate paths',[10, -10, 9, -10]],
 ['15 · Separate paths',[-3, -4, 17, 3]],
 ['16 · Separate paths',[-10, 7, -8, -6]]
];
const fields=['ax','ay','bx','by'].map(byId);
let current=null;
function card(id,z){
 const rows=[
 ['First read',z.t<0?'Never':num(z.t)],
 ['Highway onset',num(z.A)],
 ['Shift in 104 moves',xy(z.u,z.v)],
 ['Anchor',xy(z.p,z.b)],
 ['Clock G',num(z.g)],
 ['Record',z.id==='U'?'Unvisited':z.id[0]==='R'?'Ray '+z.id+' · index '+num(z.k):'Prefix '+z.id]];
 byId(id).innerHTML='<h2 class="'+id.toLowerCase()+'">'+id+' &nbsp; '+xy(z.x,z.y)+'</h2><dl>'+rows.map(([k,v])=>'<dt>'+k+'</dt><dd>'+v+'</dd>').join('')+'</dl>';
}
const poseText=([x,y,h])=>xy(x,y)+' facing '+directions[h];
function inspect(i){
 const {t,p,q,match}=current.entries[i];
 byId('inspectTitle').textContent='Move '+num(t)+' · '+(match?'Exact match':p[0]===q[0]&&p[1]===q[1]?'Headings differ':'Apart');
 byId('inspectText').innerHTML='<b class="a">A</b> '+poseText(p)+'<br><b class="b">B</b> '+poseText(q);
 const next=current.hits.find(j=>j>i);
 const jump=byId('jump');
 jump.hidden=current.hits.length===0;
 jump.textContent=next===undefined?'First match ↶':'Next match →';
 jump.onclick=()=>inspect(next??current.hits[0]);
 buttons.forEach((b,j)=>b.setAttribute('aria-pressed',String(i===j)));
}
function render(result){
 current=result;
 const {a,b,start,hits,entries,same,drift,common,lag}=current;
 let title,explain;
 if(same){
  title='Identical boards';explain='Both ants agree from move zero. The seven examples with 17 matches each use distinct paths.';
 }else if(!drift){
  title='Different highway directions';explain='Any matches are temporary. No clock shift can align these routes permanently.';
 }else if(common&&lag===0n){
  title='Synchronized';
  if((a.id==='P531'&&b.id==='P77')||(b.id==='P531'&&a.id==='P77')){
   explain='The last disagreement is at move 3,152. The ants agree permanently from move 3,153, long before either highway begins.';
  }else if((a.id==='R46'||b.id==='R46')&&a.id!==b.id){
   explain='These two starts form a class of exactly two. They agree permanently from move '+num(start)+', the later highway onset.';
  }else{
   explain='Every pose agrees from move '+num(start)+' onward. Permanent agreement may begin earlier.';
  }
 }else if(common){
  title='One route, two clocks';explain='For the same late pose, '+(lag>0n?'A':'B')+' needs '+num(lag>0n?lag:-lag)+' more moves than '+(lag>0n?'B':'A')+'. The count here compares equal times.';
 }else{
  title=hits.length?'Meetings without merging':'Separate routes';explain='Their drift agrees, but their anchors differ. No clock shift can make all later poses agree.';
 }
 byId('title').textContent=title;
 byId('explain').textContent=explain;
 byId('n').textContent=hits.length;
 byId('percent').textContent=(hits.length*100/104).toLocaleString('en-US',{maximumFractionDigits:2})+'%';
 byId('window').hidden=!drift;
 byId('aside').hidden=drift;
 card('A',a);card('B',b);
 if(!drift)return;
 byId('about').textContent='Offset 0 is move '+num(start)+', when both highways are active. Select an offset to compare poses. The pattern repeats every 104 moves.';
 buttons.forEach((b,i)=>{
  b.className=entries[i].match?'hit':'';
  b.setAttribute('aria-label','Offset '+i+(entries[i].match?', match':', no match'));
 });
 inspect(hits[0]??0);
}
const buttons=Array.from({length:104},(_,i)=>{
 const b=document.createElement('button');b.textContent=i;b.onclick=()=>inspect(i);byId('grid').appendChild(b);return b;
});
function compare(){
 const values=fields.map(e=>e.value.trim().replace('−','-'));
 const invalid=values.findIndex(x=>!/^[-+]?\d+$/.test(x));
 const error=byId('error');
 error.hidden=invalid<0;
 if(invalid>=0){
  error.textContent='Enter four whole numbers. Results still show the last valid pair.';fields[invalid].focus();return;
 }
 render(pair(...values.map(BigInt)));
}
const select=byId('preset');
examples.forEach(([name],i)=>select.add(new Option(name,i)));
select.add(new Option('Custom coordinates','custom'));
const choose=i=>{fields.forEach((f,j)=>f.value=String(examples[i][1][j]));compare()};
select.onchange=()=>{if(select.value!=='custom')choose(+select.value)};
fields.forEach(f=>f.oninput=()=>{select.value='custom'});
byId('form').onsubmit=e=>{e.preventDefault();compare()};
choose(0);
</script>
</body></html>
'''
html=template.replace('__SEEDS__',encode(seeds)).replace('__WORDS__',encode(words))
Path('Ant-One-Black-Explorer.html').write_text(html,encoding='utf-8')


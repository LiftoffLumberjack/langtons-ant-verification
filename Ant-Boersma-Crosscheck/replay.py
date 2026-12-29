"""Use python3 -B replay.py [records | geometry | examples | near | far | all].
No network. All runs use temporary storage. JOBS controls parallelism."""
import os,sys,shutil,subprocess,tempfile,hashlib,collections,concurrent.futures
from pathlib import Path
from confirm import root,check,mapping,confirm,exc,fam,table
from predictions import collect,records,cached
from counts import check_counts
if not __debug__:raise SystemExit('Enable assertions')
def run(cmd,**kw):
 return subprocess.run(cmd,stdout=subprocess.PIPE,check=True,**kw).stdout
def build(src,name):
 run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-march=native',*(['-DWW=3600','-ftrivial-auto-var-init=zero'] if name=='far' else []),src,'-o',name])
def saved(name,content):
 assert (root/name).read_bytes()==content,name
 print('PASS',name,flush=True)
def sanity():
 for line in (root/'SHA256SUMS').read_text().splitlines():
  digest,p=line.split('  ',1)
  assert hashlib.sha256((root/p).read_bytes()).hexdigest()==digest,p
 confirm()
 check_counts()
 rows=table('near.csv')
 assert len(rows)==24 and {(t,i) for t,i,*_ in rows}=={(t,i) for t in range(2) for i in range(12)}
 for t,i,m,n,fail,steps,longest in rows:
  expected=(1041726,1639680)[t]
  assert m==12 and n==len(range(i,expected,m)) and not fail and steps>=1024*n and 1024<=longest<=30001024
 assert sum(q[3] for q in rows)==2681406
 print("Recorded near highways",sum(q[3] for q in rows),"post-contact steps",sum(q[5] for q in rows))
 cached()
def geometry():
 saved('contact.log',run([sys.executable,'-B',str(root/'contact.py')],cwd=root))
 for name in ('exceptions','joins'):
  saved(name+'.log',run([sys.executable,'-B',name+'.py'],cwd='baseline'))
 build('Cover.cpp','geo')
 saved('coverage.log',run(['./geo']))
 saved('mapping.csv',Path('mapping.csv').read_bytes())
 run([sys.executable,'-B','residual.py'])
 saved('residual.txt',Path('residual.txt').read_bytes())
 build('Large.cpp','large')
 saved('residual.csv',run(['./large'],input=Path('residual.txt').read_bytes()))
 build('Audit.cpp','audit')
 saved('residual-audit.txt',run(['./audit','2','0','1'],input=Path('residual.txt').read_bytes()))
 build('boersma/cover.cpp','original')
 saved('original.log',run(['./original','200','200'],input=Path('families.txt').read_bytes()))
def examples():
 run([sys.executable,'-B','points.py'])
 for p in ('small.txt','large.txt'):saved(p,Path(p).read_bytes())
 build('Large.cpp','large')
 saved('large.csv',run(['./large'],input=Path('large.txt').read_bytes()))
 build('Audit.cpp','audit')
 saved('walks.txt',run(['./audit','2','0','1'],input=Path('small.txt').read_bytes()))
def batch(job,args):
 with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS','2'))) as pool:
  todo=[pool.submit(job,a) for a in args]
  for i,f in enumerate(concurrent.futures.as_completed(todo)):
   f.result()
   print('Completed',i+1,'of',len(todo),flush=True)
def near():
 build('Audit.cpp','audit')
 rows=table('near.csv')
 def one(row):
  t,i,m,*_=row
  p=subprocess.run(['./audit',str(t),str(i),str(m)],capture_output=True,check=True)
  assert not p.stdout
  fields=p.stderr.decode().splitlines()[-1].split()
  assert fields[0]=='DONE' and tuple(map(int,fields[1:-1]))==row
 batch(one,rows)
def far():
 s=Path('boersma/far.cpp').read_text()
 line='V2 start, x, end;'
 assert s.count(line)==1
 Path('far-safe.cpp').write_text(s.replace(line,'V2 start{}, x{}, end{};'))
 build('far-safe.cpp','far')
 d=Path('runs');d.mkdir()
 def one(arg):
  k,i,m=arg
  r=run(['./far',str(k),str(i),str(m)],env=dict(os.environ,LIST='1',PREDICT='1',FAMILIES='families.txt'))
  assert b'open 0 ' in r and b'OPEN' not in r
  (d/f'{k}.{i}.{m}').write_bytes(r)
 groups=collections.Counter(r[0] for r in fam)
 jobs=[(k,i,m) for k,a in sorted(groups.items()) for m in [(a+149)//150] for i in range(m)]
 batch(one,jobs)
 saved('families-replayed.txt',records(collect(d)).encode())
 build('Overlap.cpp','overlap')
 for f in ['walks.txt','families-replayed.txt']:shutil.copyfile(root/f,f)
 saved('overlaps.log',run(['./overlap']))
if __name__=='__main__':
 mode=sys.argv[1] if len(sys.argv)>1 else 'records'
 parts={'geometry':geometry,'examples':examples,'near':near,'far':far}
 assert mode in [*parts,'all','records']
 sanity()
 if mode!='records':
  with tempfile.TemporaryDirectory() as t:
   old=Path.cwd()
   try:
    os.chdir(t)
    for x in list(root.glob('*.cpp'))+[root/'families.txt',root/'tails-after-97.csv',root/'points.py',root/'residual.py']:shutil.copyfile(x,x.name)
    for x in ['baseline','boersma']:shutil.copytree(root/x,x)
    for k,action in parts.items():
     if mode in ('all',k):action()
   finally:os.chdir(old)
 print('PASS',mode)

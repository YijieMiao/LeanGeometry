"""Build the additional heat imports against the pinned LeanGeometry checkout."""
from pathlib import Path
import re,os,concurrent.futures as cf,subprocess,sys,hashlib
import shutil, csv
d=Path(sys.argv[1]).resolve()
repo=Path.cwd()
base=repo/'external/differential-geometry'
paths=list(map(Path,os.environ['LEAN_PATH'].split(':')))
obj=base/'.lake/build/lib/lean'
out=d/'heatOut'
out.mkdir(exist_ok=True)
def path(m,ext):return Path(m.replace('.','/')+ext)
graph={}
missing={}
def visit(m):
 if m in graph:return
 if (obj/path(m,'.olean')).exists():return
 if not (base/path(m,'.lean')).exists():
  if not any((p/path(m,'.olean')).exists() for p in paths):missing[m]=1
  return
 src=(base/path(m,'.lean')).read_text()
 src=re.sub(r'/-[\s\S]*?-/','',src)
 graph[m]=set(re.findall(r'^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',src,re.M))
 for v in graph[m]:visit(v)
visit('DifferentialGeometry.Analysis.Heat.Kernel.Representation')
print(len(graph),len(missing),list(missing)[:10])
print(sorted(graph)[:6])
from graphlib import TopologicalSorter
import time
assert not missing
start=time.time()
for f in (obj/'DifferentialGeometry').rglob('*'):
 if f.is_file() and f.name.endswith(('.ir','.olean','.olean.private','.olean.server')):
  dst=out/f.relative_to(obj)
  if not dst.exists():
   dst.parent.mkdir(exist_ok=True,parents=True)
   dst.symlink_to(f)
env=os.environ.copy()
env['LEAN_PATH']=str(out)+':'+os.environ['LEAN_PATH']
lean=os.environ.get('LEAN_EXE') or shutil.which('lean')
logdir=d/'heatLogs';logdir.mkdir(exist_ok=True)
g={m:graph[m]&graph.keys() for m in graph}
order=list(TopologicalSorter(g).static_order())
(d/'heat-roots.txt').write_text(''.join(m+'\n' for m in order))
here=Path(__file__).resolve().parent
adapt=here/'heatAdapt'
with (here/'heat-inputs.tsv').open() as f:
 inputs={r['module']:r for r in csv.DictReader(f,delimiter='\t')}
if set(inputs)!=set(graph):
 raise ValueError('Heat import closure differs from heat-inputs.tsv. Check the root build and dependency versions.')
def job(m):
 origin=base/path(m,'.lean')
 row=inputs[m]
 if hashlib.sha256(origin.read_bytes()).hexdigest()!=row['original_sha256']:
  raise ValueError('Unexpected Qin source for '+m)
 src=origin if row['original_sha256']==row['compiled_source_sha256'] else adapt/path(m,'.lean')
 if hashlib.sha256(src.read_bytes()).hexdigest()!=row['compiled_source_sha256']:
  raise ValueError('Unexpected heat source for '+m)
 dest=out/path(m,'.olean');dest.parent.mkdir(exist_ok=True,parents=True)
 mark=logdir/(m+'.ok')
 sig=hashlib.sha256(src.read_bytes()).hexdigest()
 if not os.getenv('HEAT_RESUME'):assert not (mark.exists() or dest.exists()),'Use a fresh build directory'
 if mark.exists() and dest.exists() and mark.read_text()==sig:return 0
 with (logdir/(m+'.log')).open('wb') as f:
  r=subprocess.run([lean,'-j2','-DwarningAsError=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-R',str(base if src==origin else adapt),'-o',str(dest),str(src)],env=env,cwd=repo,stdout=f,stderr=subprocess.STDOUT)
 if r.returncode:
  print('FAILED',m,(logdir/(m+'.log')).read_text()[:500],flush=True)
  return 1
 mark.write_text(sig)
 return 0
ts=TopologicalSorter(g);ts.prepare()
count=0;failed=[]
with cf.ThreadPoolExecutor(max_workers=int(os.getenv("HJOBS","6"))) as pool:
 live={}
 while ts.is_active():
  for n in ts.get_ready():live[pool.submit(job,n)]=n
  if not live:break
  done,_=cf.wait(live,return_when=cf.FIRST_COMPLETED)
  for f in done:
   m=live.pop(f)
   if f.result():failed.append(m);continue
   ts.done(m);count+=1
   print(count,round(time.time()-start),m,flush=True)
print('complete',count,len(g),failed);sys.exit(count!=len(g))

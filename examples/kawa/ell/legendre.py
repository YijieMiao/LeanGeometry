from pathlib import Path
import re,os,subprocess,sys,hashlib
out=Path(sys.argv[1]).resolve()/'regularity'
out.mkdir(exist_ok=True,parents=True)
base=Path.cwd()/'external/differential-geometry'
heat=Path(sys.argv[2]).resolve()
def path(m,e):return Path(m.replace('.','/')+e)
graph={}
def visit(m):
 if m in graph or not m.startswith('DifferentialGeometry.'):return
 if (heat/path(m,'.olean')).exists():return
 src=(base/path(m,'.lean')).read_text()
 src=re.sub(r'/-[\s\S]*?-/','',src)
 graph[m]=set(re.findall(r'^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)',src,re.M))
 for v in graph[m]:visit(v)
visit('DifferentialGeometry.Analysis.Schauder.Elliptic.LegendreSystemHigherRegularity')
print(len(graph),list(graph))
from graphlib import TopologicalSorter
for f in (heat/'DifferentialGeometry').rglob('*'):
 if f.is_file() and f.name.endswith(('.ir','.olean','.olean.private','.olean.server')):
  dst=out/f.relative_to(heat)
  if not dst.exists():
   dst.parent.mkdir(exist_ok=True,parents=True)
   dst.symlink_to(f)
env=os.environ.copy()
env['LEAN_PATH']=str(out)+':'+str(heat)+':'+env['LEAN_PATH']
for m in TopologicalSorter({k:v&graph.keys() for k,v in graph.items()}).static_order():
 src=base/path(m,'.lean')
 dest=out/path(m,'.olean')
 dest.parent.mkdir(parents=True,exist_ok=True)
 print('Building',m,hashlib.sha256(src.read_bytes()).hexdigest(),flush=True)
 subprocess.run([os.environ.get('LEAN_EXE','lean'),'-j3','-DwarningAsError=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-R',str(base),'-o',str(dest),str(src)],env=env,check=True)

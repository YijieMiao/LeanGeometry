from pathlib import Path
import subprocess,re,os,sys
root=Path.cwd()
d=root/'external/differential-geometry'
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True)
os.environ['LEAN_PATH']=str(out)+':'+os.environ['LEAN_PATH']
sup=set(re.findall(r'"(DifferentialGeometry\.[^"]+)"',(d/'lakefile.toml').read_text()))
seen=set()
def run(m):
 if m in seen:return
 seen.add(m)
 f=m.replace('.','/')+'.lean'
 src=d/f
 for n in re.findall(r'^(?:public |private )?import (?:all )?(DifferentialGeometry\.[\w.]+)',src.read_text(),re.M):run(n)

 of=out/(f[:-5]+'.olean')
 of.parent.mkdir(parents=True,exist_ok=True)

 print(m,flush=True)
 with (out/(m+'.log')).open('w') as log:
  ret=subprocess.run(['lean','-DmaxSynthPendingDepth=3','-DautoImplicit=false','-DwarningAsError=true','-R',str(d),'-o',str(of),str(src)],stdout=log,stderr=subprocess.STDOUT)
 if ret.returncode:print((out/(m+'.log')).read_text()[:660]);sys.exit(1)
run('DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatPotential.PositiveDefinite')
run('DifferentialGeometry.Analysis.Calculus.Retraction.Ball')
run('DifferentialGeometry.Analysis.Schauder.Holder.Interpolation')

import hashlib
with (out/'modules.txt').open('w') as log:
 for m in sorted(seen):
  f=d/(m.replace('.','/')+'.lean')
  print(hashlib.sha256(f.read_bytes()).hexdigest(),m,file=log)
print('strict modules',len(seen),'additional',len(seen-sup))

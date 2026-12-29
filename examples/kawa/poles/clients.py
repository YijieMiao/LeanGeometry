"""Run the public callers in separate processes and keep the compiler logs."""
import os, sys, subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
here=Path(__file__).resolve().parent.parent/'validation/poles'
out=Path(sys.argv[1]).resolve()
out.mkdir(parents=True,exist_ok=True)
def run(f):
    log=out/(f.stem+'.log')
    with log.open('wb') as stream:
        result=subprocess.run([os.environ.get('LEAN_EXE','lean'),'-R',str(here),
            '-DwarningAsError=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3',str(f)],
            stdout=stream,stderr=subprocess.STDOUT)
    if result.returncode:
        print(log.read_text()[:1800],flush=True)
        raise RuntimeError(f.stem)
    print(f.stem,'passed',flush=True)
files=sorted(here.glob('*.lean'))
assert len(files)==10
with ThreadPoolExecutor(max_workers=int(os.environ.get('EX_JOBS','2'))) as group:
    list(group.map(run,files))
print(len(files),'independent public callers passed')

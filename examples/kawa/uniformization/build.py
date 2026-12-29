"""Strictly compile the surface uniformization and genus clients in dependency order."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from graphlib import TopologicalSorter
import subprocess, sys, os, re, shutil, hashlib
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True, parents=True)
files = {".".join(p.relative_to(here).with_suffix("").parts): p for p in here.rglob("*.lean")}
assert files
def imports(path):
    return set(re.findall(r"^(?:public |private )?import (?:all )?([\w.]+)\s*$",path.read_text(),re.M)) & files.keys()
graph = {n:imports(p) for n,p in sorted(files.items())}
order = tuple(TopologicalSorter(graph).static_order())
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def compile_one(n):
    src=files[n]
    dest=out/(n.replace(".","/")+".olean")
    dest.parent.mkdir(parents=True,exist_ok=True)
    log=out/(n+".log")
    key=out/(n+".sha256")
    sig=sha(src)+"".join((out/(d+".sha256")).read_text().split()[0] for d in sorted(graph[n]))
    sig=hashlib.sha256(sig.encode()).hexdigest()
    if os.getenv("EX_RESUME")=="1" and key.exists() and key.read_text()==sig and dest.exists():
        return
    with log.open("wb") as f:
        code=subprocess.run([os.environ.get("LEAN_EXE","lean"),"-R",str(here),("-DrelaxedAutoImplicit=false" if n.startswith(("RiemannDynamics.","RMT4.")) else "-DautoImplicit=false"),
            "-DmaxHeartbeats=1600000",
            "-DmaxSynthPendingDepth=3","-DwarningAsError=true","-o",str(dest),str(src)],stdout=f,stderr=subprocess.STDOUT).returncode
    if code:
        print(log.read_text()[:2400])
        raise RuntimeError(n)
    key.write_text(sig)
    print(n,"passed",flush=True)
sorter=TopologicalSorter(graph)
sorter.prepare()
with ThreadPoolExecutor(max_workers=int(os.getenv("EX_JOBS","2"))) as pool:
    from concurrent.futures import wait,FIRST_COMPLETED
    running={}
    while sorter.is_active():
        for name in sorter.get_ready(): running[pool.submit(compile_one,name)]=name
        for task in wait(running,return_when=FIRST_COMPLETED)[0]:
            task.result()
            sorter.done(running.pop(task))
(out/"uniform-objects.txt").write_text("".join(n+"\n" for n in order))
print(len(files),"strictly compiled files")

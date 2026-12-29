"""Strictly compile the local finite-time singularity files in dependency order."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from graphlib import TopologicalSorter
import subprocess, sys, os, re, shutil, hashlib
here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True, parents=True)
files = {p.stem: p for p in here.glob("*.lean")}
assert files
def imports(path):
    return set(re.findall(r"^(?:public )?import (?:all )?(\w+)\s*$",path.read_text(),re.M)) & files.keys()
graph = {n:imports(p) for n,p in sorted(files.items())}
order = tuple(TopologicalSorter(graph).static_order())
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def compile_one(n):
    src=files[n]
    dest=out/(n+".olean")
    log=out/(n+".log")
    key=out/(n+".sha256")
    sig=sha(src)+"".join((out/(d+".sha256")).read_text().split()[0] for d in sorted(graph[n]))
    sig=hashlib.sha256(sig.encode()).hexdigest()
    if os.getenv("EX_RESUME")=="1" and key.exists() and key.read_text()==sig and dest.exists():
        return
    with log.open("wb") as f:
        code=subprocess.run([os.environ.get("LEAN_EXE","lean"),"-R",str(here),"-DautoImplicit=false",
            "-DmaxSynthPendingDepth=3","-DwarningAsError=true","-o",str(dest),str(src)],stdout=f,stderr=subprocess.STDOUT).returncode
    if code:
        print(log.read_text()[:2400])
        raise RuntimeError(n)
    key.write_text(sig)
    print(n,"passed",flush=True)
sorter=TopologicalSorter(graph)
sorter.prepare()
with ThreadPoolExecutor(max_workers=int(os.getenv("EX_JOBS","2"))) as pool:
    while sorter.is_active():
        names=sorter.get_ready()
        list(pool.map(compile_one,names))
        sorter.done(*names)
(out/"finite-objects.txt").write_text("".join(n+"\n" for n in order))
print(len(files),"strictly compiled files")

"""Run from the paper directory with lake env python3 scripts/check.py [--kernel]."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--kernel", action="store_true", help="also run leanchecker per nonempty module")
parser.add_argument("--audit-only", action="store_true", help="only audit declarations and dependency edges")
parser.add_argument("--jobs", type=int, default=2)
args = parser.parse_args()
is_bridge = Path("KawaQin.lean").is_file()
if not is_bridge:
    os.chdir(Path(__file__).resolve().parents[1])
if "LEAN_PATH" not in os.environ:
    raise SystemExit("Use lake env python3 scripts/check.py")
os.environ["LEAN_NUM_THREADS"] = "1"
expected = {"KAWANegative", "LeanWorkspace.KAWA"}
expected.update("LeanWorkspace.KAWA." + p.stem for p in Path("LeanWorkspace/KAWA").glob("*.lean"))
if is_bridge:
    expected = {"KawaQin"} | {"KawaQin." + p.stem for p in Path("KawaQin").glob("*.lean")}
logs = Path(".lake/audit")
logs.mkdir(parents=True, exist_ok=True)

def run(tag, cmd, data=""):
    p = subprocess.run(cmd, input=data, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (logs / (tag + ".log")).write_text(p.stdout)
    if p.returncode or re.search(r"(?im)\b(?:warning|error):", p.stdout):
        raise RuntimeError(tag + "\n" + p.stdout[-1800:])
    print("passed", tag, flush=True)
    return p.stdout

def lean(path):
    return run(path.parent.name + "-" + path.stem,
               ["lean", "-DwarningAsError=true", "--stdin"], path.read_text())

def replay(name):
    output = run(name, ["leanchecker", "--verbose", name])
    if ("replaying " + name) not in output.splitlines():
        raise RuntimeError("Missing kernel replay for " + name)

audit = lean(Path("checks/inspect.txt"))
modules = {m: int(n) for m,n in re.findall(r"^MODULE (\S+) (\d+)$", audit, re.M)}
rows = re.findall(r"^AX (\S+) (\S+) \[([^\]]*)\]$", audit, re.M)
counts = Counter(m for m,_,_ in rows)
if set(modules) != expected or not rows or any(counts[m] != n for m,n in modules.items()):
    raise SystemExit(f"Incomplete module audit {set(modules) ^ expected}, {len(rows)} records")
if len(re.findall(r"^'.*?' (?:depends on axioms|does not depend on any axioms)", audit, re.M)) != len(rows):
    raise SystemExit("Incomplete #print axioms output")
if len({(m,n) for m,n,_ in rows}) != len(rows):
    raise SystemExit("Duplicate module/declaration pair")
# Lean may generate the same equations and simp lemmas in different modules.
# Re-import every affected module independently before accepting these rows.
repeated = {n for n,k in Counter(n for _,n,_ in rows).items() if k > 1}
for name in sorted(repeated):
    results = set()
    for m,n,a in rows:
        if n != name:
            continue
        cmd = f"""import {m}
import Mathlib.Util.AssertNoSorry
assert_no_sorry {n}
#print axioms {n}
#print {n}
"""
        out = run(m + "-" + n, ["lean", "-DwarningAsError=true", "--stdin"], cmd)
        found = re.search(r"depends on axioms: \[(.*?)\]", out)
        if set(found[1].split(", ") if found else []) != set(a.replace(",", " ").split()):
            raise SystemExit("Mismatched dependencies in " + m)
        results.add(out)
    if len(results) != 1:
        raise SystemExit("Conflicting generated constants " + name)
table = ["module\tdeclaration\tvisibility\taxioms\n"]
for m,n,a in sorted(rows):
    if not set(a.replace(",", " ").split()) <= {"propext","Quot.sound","Classical.choice"}:
        raise SystemExit(f"Unexpected axioms {n} {a}")
    a = " ".join(a.split()) or "[]"
    vis = "private" if n.startswith("_private.") else "public"
    table.append(f"{m}\t{n}\t{vis}\t{a}\n")
(logs / "axioms.tsv").write_text("".join(table))
edges = lean(Path("checks/edges.txt"))
pairs = sorted(re.findall(r"^EDGE (\S+) (\S+)$", edges, re.M))
witness = "KAWA.integral_metricTrace_exact" if is_bridge else "KAWA.negative_uniform_rescaled"
if not any(a == witness for a,_ in pairs):
    raise SystemExit("Missing dependencies for " + witness)
(logs / "edges.tsv").write_text("declaration\tuses\n" + "".join(f"{a}\t{b}\n" for a,b in pairs))
if args.audit_only:
    print(f"{len(rows)} declarations in {len(modules)} modules, {len(pairs)} edges. No test files replayed.")
    raise SystemExit(0)
tests = sorted(set(Path("checks").glob("*.txt")) - {Path("checks/edges.txt"), Path("checks/inspect.txt")})
tests.extend(sorted(Path("review").glob("*.txt")))
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    list(pool.map(lean, tests))
    if args.kernel:
        list(pool.map(replay, sorted(m for m,n in modules.items() if n)))
print(f"{len(rows)} declarations in {len(modules)} modules, {len(pairs)} edges, {len(tests)} test files.")
if args.kernel:
    print("Kernel replay passed for all", sum(n > 0 for n in modules.values()), "nonempty modules")

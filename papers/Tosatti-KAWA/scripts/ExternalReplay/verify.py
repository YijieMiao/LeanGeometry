#!/usr/bin/env python3
"""Incremental kernel and source checks for the Qin dependencies of KAWA."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
PIN = "260d78bde1734eea2c25ed8b015c254d680f481f"
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def run(args, **kwargs):
    result = sp.run(args, env=ENV, stdout=sp.PIPE, **kwargs)
    if result.returncode:
        detail = result.stdout
        if isinstance(detail, bytes):
            detail = detail.decode(errors="replace")
        raise RuntimeError(f"{args[0]} exited with {result.returncode}. {detail}")
    return result.stdout


def make_driver(lean, shared, dest):
    """Insert only local files. Stop if the expected Lean implementation changed."""
    version = run([lean, "--version"], text=True).strip()
    require("version 4.36.0," in version, "Expected the Lean 4.36.0 toolchain")
    print(version)
    prefix = Path(run([lean, "--print-prefix"], text=True).strip())
    installed = (prefix / "src/lean/Lean/Replay.lean").read_text()
    start = installed.index("namespace Lean.Kernel.Environment\n")
    stop = installed.index("\nend Kernel.Environment\n", start)
    kernel = installed[start:stop] + "\nend Lean.Kernel.Environment\n"
    for old, new in [
        ("namespace Replay\n", "namespace ReplayProbe\n"),
        ("end Replay\n", "end ReplayProbe\n"),
        ("open Replay\n", "open ReplayProbe\n"),
        ("public def replay (", "def probeReplay ("),
        ("addDeclCore 0 0 d", "addDeclCore 35000000 0 d"),
    ]:
        require(kernel.count(old) == 1, "Unexpected Lean replay source near " + old)
        kernel = kernel.replace(old, new)
    common = shared.read_text()
    common = common[:common.index("def audit (withQin : Bool)")]
    dest.write_text(common + "end ImportAudit\n" + kernel +
                    (HERE / "Driver.lean.in").read_text())


def check_tree(qin, git, modules):
    raw = run(["git", "-C", git, "ls-tree", "-rz", PIN, "--", "DifferentialGeometry"])
    expected = {}
    for entry in raw.split(b"\0"):
        if entry:
            meta, name = entry.split(b"\t", 1)
            expected[name.decode()] = meta.split()[-1].decode()
    for m, *_ in modules:
        name = m.replace(".", "/") + ".lean"
        contents = (qin / name).read_bytes()
        blob = b"blob " + str(len(contents)).encode() + b"\0" + contents
        require(expected.get(name) == hashlib.sha1(blob).hexdigest(), "Git mismatch " + m)
    print(f"Matched {len(modules)} source files against {PIN}.")


def inventory(command, check_axioms, verbose):
    lines = run(command + ["axioms" if check_axioms else "inventory"], text=True).splitlines()
    modules = []
    for line in lines:
        if line.startswith("MODULE "):
            _, i, m, s, t, u, p = line.split()
            require(int(i) == len(modules) + 1 and m.startswith("DifferentialGeometry."),
                    "Unexpected import inventory")
            modules.append((m, int(s), int(t), int(u), int(p)))
        if verbose or not line.startswith(("MODULE ", "Excluded ")):
            print(line)
    require(len(modules) == 1383, "Unexpected Qin module count")
    if check_axioms:
        require(any(line.startswith("Checked ") for line in lines), "Missing closure check")
    describe("Inventory", modules)
    return modules


def describe(label, rows):
    s, t, u, p = [sum(m[j] for m in rows) for j in (1, 2, 3, 4)]
    print(f"{label}: {len(rows)} modules, {s + u + p} entries, {s} safe, "
          f"{t} theorems, {u} unsafe, {p} partial.", flush=True)


def source_check(lean, command, qin, tmp, row):
    m, s, _, u, p = row
    rel = Path(m.replace(".", "/"))
    obj = (tmp / rel).with_suffix(".olean")
    obj.parent.mkdir(exist_ok=True, parents=True)
    sp.run([lean, "-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false",
            "-DmaxSynthPendingDepth=3", "-Dpp.unicode.fun=true", "-o", obj,
            rel.with_suffix(".lean")], cwd=qin, env=ENV, check=True)
    result = run(command + ["compare", m, obj], text=True).strip()
    require(result == f"MATCH {m} {s + u + p}", "Source comparison failed " + m)
    print(result, flush=True)


def replay(lean, command, qin, tmp, modules, lo, hi, verbose):
    passed, rebuilt = [], []
    i = lo
    while i <= hi:
        proc = sp.Popen(command + ["replay", str(i), str(hi)], env=ENV,
                        stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        errors = []
        checking = None
        for line in proc.stdout:
            line = line.rstrip()
            if line.startswith(("CHECK ", "OK ")):
                state, number, name = line.split()
                require(int(number) == i and name == modules[i - 1][0], "Range out of order")
                if state == "OK":
                    require(checking == name, "Missing start marker")
                    passed.append(modules[i - 1])
                    checking = None
                    if verbose or i % 50 == 0 or i == hi:
                        print(line, flush=True)
                    i += 1
                else:
                    checking = name
            else:
                errors.append(line)
        status = proc.wait()
        if status == 0:
            require(i == hi + 1 and checking is None, "Incomplete replay")
            break
        why = "\n".join(errors)
        require(status == 1 and checking is not None and
                re.fullmatch(r"uncaught exception: while replaying declaration '[^\n]+':\n"
                             r"\(kernel\) deterministic timeout", why), why or f"Exit {status}")
        print(f"Rechecking module {i} from source after {why}", flush=True)
        source_check(lean, command, qin, tmp, modules[i - 1])
        rebuilt.append(modules[i - 1])
        i += 1
    require(len(passed) + len(rebuilt) == hi - lo + 1, "Gap in verification")
    describe("Kernel replay", passed)
    describe("Source compile and ConstantInfo comparison", rebuilt)
    print(f"Verified inclusive range {lo}..{hi}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--qin", type=Path, default=Path(".lake/packages/DifferentialGeometry"))
    parser.add_argument("--git-tree", type=Path, help="separate Git checkout for source hashes")
    parser.add_argument("--shared", type=Path, default=HERE.parent / "ReplayImports.lean")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--end", type=int, default=1383)
    parser.add_argument("--verbose", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--audit-only", action="store_true")
    group.add_argument("--replay-only", action="store_true")
    group.add_argument("--source-only", type=int, metavar="INDEX")
    group.add_argument("--inventory-only", action="store_true")
    args = parser.parse_args()
    require(1 <= args.start <= args.end <= 1383, "Expected 1 <= start <= end <= 1383")
    require(ENV.get("LEAN_PATH"), "Run with lake env in QinBridge")
    ENV["LEAN_PATH"] = os.pathsep.join(str(Path(p).resolve())
                                      for p in ENV["LEAN_PATH"].split(os.pathsep) if p)
    executable = shutil.which(args.lean)
    require(executable, "Cannot locate Lean")
    args.lean = os.path.abspath(executable)
    qin = args.qin.resolve()
    with tempfile.TemporaryDirectory(prefix="qin-replay-") as directory:
        tmp = Path(directory)
        driver = tmp / "Driver.lean"
        make_driver(args.lean, args.shared, driver)
        command = [args.lean, "-j1", "-s65536", "-DwarningAsError=true", "--run", driver]
        audit = not args.replay_only and args.source_only is None and not args.inventory_only
        modules = inventory(command, audit, args.verbose)
        check_tree(qin, args.git_tree or qin, modules)
        if args.source_only is not None:
            require(1 <= args.source_only <= len(modules), "Invalid module index")
            source_check(args.lean, command, qin, tmp, modules[args.source_only - 1])
        elif not args.audit_only and not args.inventory_only:
            replay(args.lean, command, qin, tmp, modules, args.start, args.end, args.verbose)


if __name__ == "__main__":
    main()

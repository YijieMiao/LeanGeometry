"""Regenerate the chapter index from docs/progress.tsv and validate source links."""
from pathlib import Path
from collections import Counter
import csv
import re

docs = Path(__file__).resolve().parents[1] / "docs"
rows = list(csv.DictReader((docs / "progress.tsv").open(), delimiter="\t"))
index = docs / "Checklist.md"
status = ["原结论已证", "定义已实现", "反例及订正已证", "部分完成", "尚未完成"]
numbered = [r for r in rows if r["ID"][0].isdigit()]
claims = [r for r in numbered if r["kind"] in ("Lemma", "Proposition", "Theorem", "Corollary")]
other = [r for r in rows if not r["ID"][0].isdigit()]
if len({r["ID"] for r in rows}) != len(rows):
    raise SystemExit("Duplicate source identifiers")
ledger = list(csv.DictReader((docs / "order.tsv").open(), delimiter="\t"))
if {r["ID"]:r["prerequisites"].replace(" ","") for r in ledger} != {r["ID"]:r["prerequisites"].replace(" ","") for r in rows}:
    raise SystemExit("Mismatched dependency graph")
text = index.read_text()
text = text[:text.index("## 第 1 节")].rstrip()
for label,items in [("编号证明性命题",claims),("全部编号项目",numbered),
                    ("未编号条目",other),("全部追踪条目",rows)]:
    count = Counter(r["status"] for r in items)
    if set(count) - set(status):
        raise SystemExit("Unknown status")
    line = "| " + label + " | " + " | ".join(map(str,[len(items)]+[count[s] for s in status])) + " |"
    text = re.sub(r"^\| "+label+r" .*", line, text, flags=re.M)
    print(line)
lines = [text]
section = None
decls = set()
for tsv in docs.glob("*axioms.tsv"):
    decls.update(r["declaration"] for r in csv.DictReader(tsv.open(), delimiter="\t"))
for r in rows:
    key = r["ID"]
    chapter = re.search(r"\d",key)[0]
    if section != chapter:
        section = chapter
        lines += ["",f"## 第 {chapter} 节","",
                  "| 原文 | 页 | 类型 | 数学陈述 | 直接依赖 | 状态 | Lean 声明和缺口 |",
                  "| --- | --- | --- | --- | --- | --- | --- |"]
    links = []
    names,locs = r["declarations"].split(),r["sourceLinks"].split()
    if len(names)!=len(locs):
        raise SystemExit(f"{key} missing source location")
    for name,loc in zip(names,locs):
        if name == "—":
            continue
        f,at = loc.split("#L")
        if not 0 < int(at) <= len((docs / f).read_text().splitlines()):
            raise SystemExit(f"Broken line link {loc}")
        if name not in decls:
            raise SystemExit(f"{key} refers to a declaration missing from the audit: {name}")
        links.append(f"[{name}]({loc})")
    ref = re.search(r"\d+",r["page"])[0]
    label = f'[{r["page"]}](https://arxiv.org/pdf/1508.04823v5#page={ref})'
    cells = [f"`{key}`",label,r["kind"],r["statement"],r["prerequisites"],r["status"],
             " ".join(links+[r["result"]]).strip() or "—"]
    lines.append("| " + " | ".join(s.replace("|","\\|") for s in cells) + " |")
index.write_text("\n".join(lines)+"\n")

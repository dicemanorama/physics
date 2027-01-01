"""Trace which definitions in Formulation.lean depend on the inference system.

Formulation.lean states every term of `Physics.oneLaw` using only Mathlib. This reads the source
text, so it needs no Lean install. It resolves names by namespace, `open`, and the two dot-notation
calls the file uses (S.CI, S.MU and law.covers). It is a text-level trace, not Lean's own.

Usage: python3 xray/trace.py [--json]
"""
import json, pathlib, re, sys

SRC = (pathlib.Path(__file__).resolve().parent.parent / "Formulation.lean").read_text()
blank = lambda m: re.sub(r"[^\n]", " ", m.group())
code = re.sub(r"--[^\n]*", blank, re.sub(r"/-.*?-/", blank, SRC, flags=re.S))
KIND = re.compile(r"(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|local|scoped)\s+)*"
                  r"(def|abbrev|structure|inductive|notation)\s*(\S+)")
BREAK = re.compile(r"(@\[expose\] public section|section|noncomputable section|open|variable|universe|public|module|set_option)\b|@\[expose\]")

ns, decls, opens, cur = [], [], [], None
for no, line in enumerate(code.split("\n"), 1):
    if m := re.match(r"namespace (\S+)", line):
        ns.append(m[1]); cur = None
    elif m := re.match(r"end(?: (\S+))?\s*$", line):
        if m[1] and ns and ns[-1] == m[1]: ns.pop()
        cur = None
    elif BREAK.match(line):
        if line.startswith("open "): opens.append((no, ".".join(ns), line.split()[1:]))
        cur = None
    elif m := KIND.match(line):
        cur = dict(kind=m[1], name=".".join(ns + [m[2].strip('":')]), ns=ns[:], line=no, text=line[m.end():] + "\n")
        decls.append(cur)
    elif cur: cur["text"] += line + "\n"
decls = [d for d in decls if d["kind"] != "notation"]
names = {d["name"]: d for d in decls}
assert len(names) == len(decls)

def resolve(token, d):
    parts = token.split(".")
    for k in range(len(parts), 0, -1):
        t = ".".join(parts[:k])
        for j in range(len(d["ns"]), -1, -1):
            base = ".".join(d["ns"][:j])
            for extra in [""] + [o for no, scope, os in opens for o in os
                                 if no < d["line"] and ".".join(d["ns"]).startswith(scope)]:
                n = ".".join(x for x in (base, extra, t) if x)
                if n in names: return n

def binders(text):
    """Names bound inside one declaration, which hide global names. Binder groups hold bare names."""
    found = set()
    for g in re.findall(r"[({]([^(){}:]+):", text): found |= set(g.split())
    for g in re.findall(r"(?:fun|∀|∃!?|let|∑|Σ|⨆)\s+([^,:=∈(]+?)\s*(?=,|:|=>|∈)", text): found |= set(g.split())
    return found

edges = {}
for d in decls:
    bound = {b for b in binders(d["text"]) if len(b) <= 2 or not resolve(b, d)}
    uses = {resolve(t, d) for t in re.findall(r"[^\W\d][\w'₀-₉]*(?:\.[^\W\d][\w'₀-₉]*)*", d["text"])
            if t.split(".")[0] not in bound}
    if re.search(r"\bS\.CI\b", d["text"]): uses.add("Palomar.Consequence.CI")
    if re.search(r"\bS\.MU\b", d["text"]): uses.add("Palomar.Consequence.MU")
    if ".covers" in d["text"]: uses.add("Palomar.LawFor.covers")
    edges[d["name"]] = sorted(uses - {None, d["name"]})

def closure(root):
    seen, todo = {root}, [root]
    while todo:
        for n in edges[todo.pop()]:
            if n not in seen: seen.add(n); todo.append(n)
    return seen

ROOT, INFER = "Palomar.physicalModels", "Palomar.Consequence"
used = closure(ROOT)
touch = [d["name"] for d in decls if INFER in closure(d["name"])]
# Independent of the resolver: any mention of the type or of a variable S in the source.
literal = [d["name"] for d in decls if re.search(r"\bConsequence\b|(?<![\w.])S(?![\w₀-₉])", d["text"]) or d["name"] == INFER]
if __name__ == "__main__":
    docs = {}
    lines = SRC.split("\n")
    for d in decls:
        j, buf = d["line"] - 2, []
        if j >= 0 and lines[j].rstrip().endswith("-/"):
            while True:
                buf.insert(0, lines[j].strip())
                if "/-" in lines[j]: break
                j -= 1
        docs[d["name"]] = re.sub(r"^/--?\s*|\s*-/$", "", " ".join(buf)) if buf and buf[0].startswith("/--") else ""
    if "--json" in sys.argv:
        print(json.dumps([[d["name"].removeprefix("Palomar."), d["line"], docs[d["name"]], int(d["name"] in touch), int(d["name"] in used)] for d in decls], ensure_ascii=False))
    else:
        print(f"{len(decls)} definitions; {len(used)} reachable from {ROOT}")
        print(f"{len(touch)} depend on the inference system:", *touch, sep="\n  ")
        print("literal mentions:", *literal, sep="\n  ")
        print("not reachable:", sorted(set(names) - used))
        print("who uses patterns:", [n for n in edges if "Palomar.patterns" in edges[n]])

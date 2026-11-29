#!/usr/bin/env python3
"""Make a pequalnp-proofs worktree sparse: everything but lean/PEqualNP/Outside/ (3.8 GB of merged proofs), plus the
Outside files a unit needs (its own file and the closure of its Outside imports, read from upstream/main).
  sparse_wt.py <worktree> [lease.json ...]      also keeps Outside files already untracked or modified there
  sparse_wt.py --demo                           self-check on the shared clone's upstream/main (read-only)
Templates are read with `git show upstream/main:...` or from the full shared clone, never from a sparse worktree.
"""
import json, os, re, subprocess, sys

D = "lean/PEqualNP/Outside/"
IMP = re.compile(r"^import\s+(PEqualNP\.Outside\.[A-Za-z0-9_]+)", re.M)

def git(wt, *a, ok=False):
    r = subprocess.run(["git", "-C", wt, *a], capture_output=True, text=True)
    if r.returncode and not ok: sys.exit("git %s: %s" % (" ".join(a), r.stderr.strip()))
    return r.stdout

def path(mod): return mod.replace(".", "/").join(["lean/", ".lean"])

def closure(wt, mods):
    seen, todo = set(), [m for m in mods if m.startswith("PEqualNP.Outside.")]
    while todo:
        p = path(todo.pop())
        if p in seen: continue
        seen.add(p)
        todo += IMP.findall(git(wt, "show", "upstream/main:" + p, ok=True))
    return seen

def files(wt, leases):
    keep = set()
    for f in leases:
        g = json.load(open(f))["gap"]
        keep.add(g.get("file") or D + g["id"].replace("-", "_") + ".lean")
        if g.get("kind") == "value": keep.add(D + "V_%s__k*.lean" % g["id"][2:].replace("-", "_"))   # value step: its file once k is chosen
        keep |= closure(wt, list(g.get("imports") or []))
    for line in git(wt, "status", "--porcelain", "--", D).splitlines():   # work in progress stays
        keep.add(line[3:].strip())
    return sorted(k for k in keep if k.startswith(D))

def apply(wt, leases):
    pats = ["/*", "!/" + D + "*"] + ["/" + k for k in files(wt, leases)]
    git(wt, "sparse-checkout", "set", "--no-cone", *pats)

if __name__ == "__main__":
    if sys.argv[1:] == ["--demo"]:
        clone = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../pequalnp-proofs")
        c = closure(clone, ["PEqualNP.Outside.L_meta_25594", "PEqualNP.Defs"])
        assert D + "L_meta_25594.lean" in c and all(p.startswith(D) for p in c), c
        print("sparse_wt demo ok:", len(c), "file(s) in the closure of L_meta_25594"); sys.exit(0)
    apply(sys.argv[1], sys.argv[2:])

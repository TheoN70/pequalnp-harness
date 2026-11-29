#!/usr/bin/env python3
"""pcx_sibling_find.py: merged L-pcx files on upstream/main whose main theorem looks like a side of a unit (read-only).
  python3 -I fleet-tools/pcx_sibling_find.py <lease.json> [-n 12] [--clone DIR] [--prefix L_pcx_]     (fetch upstream first)
  python3 -I fleet-tools/pcx_sibling_find.py --demo
Orchestrator 2026-11-29, after L-pcx-562 (#66822): Fable glued two merged siblings (L_pcx_553 lower + L_pcx_566 upper).
Ranks every merged statement against the unit's statement
by cosine (IDF-weighted, log-scaled token counts); prints score, path, PR, bytes. Demo: 562 ranks 566 6th, 553 9th.
ponytail: lexical similarity, not unification: it finds candidates for Fable to read, it proves nothing.
"""
import json, math, os, re, subprocess, sys
from collections import Counter

HERE = os.path.dirname(os.path.realpath(__file__))
D = "lean/PEqualNP/Outside/"
TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_.']*|\d+|[∀∃↔→∧∨¬≤<∑∏∩∪\\]|\(n\+\d+\)/\d+|2\^")
DEMO562 = "letI : \u2200 Q : Prop, Decidable Q := Classical.propDecidable\n\u2203 K : Nat, \u2200 n d : Nat,\n  let V := Fin n\n  let Port := Option (V \u00d7 V)\n  let E := K * (1 + Nat.sqrt ((n+1) * (1 + Nat.log 2 (n+2))))\n  let k := (n+1)/3\n  let host := fun (strict : Bool) =>\n    \u2203 (N : Nat) (G : Finset (Fin N \u00d7 Fin N)) (w : Fin N \u2192 Nat)\n      (p : Port \u2192 Fin N) (D S I O : Finset (Fin N)),\n      D.card \u2264 d \u2227 (\u2200 e \u2208 G, e.1 \u2209 D \u2192 e.2 \u2209 D \u2192 (e.1 \u2208 S \u2194 e.2 \u2209 S)) \u2227\n      (strict = true \u2192 I = \u2205 \u2227 O = \u2205 \u2227 Function.Injective p \u2227\n        (\u2200 z, p z \u2209 D) \u2227 (\u2200 v, 0 < w v) \u2227 \u2200 e \u2208 G, e.1 < e.2) \u2227\n      let cov := fun (C : Finset (Fin N)) => \u2200 e \u2208 G, e.1 \u2208 C \u2228 e.2 \u2208 C\n      let sel := fun (C : Finset (Fin N)) =>\n        cov C \u2227 (\u2200 B, cov B \u2192 C.sum w \u2264 B.sum w) \u2227 I \u2286 C \u2227 Disjoint O C\n      let reads := fun (C : Finset (Fin N)) (\u03c3 : Equiv.Perm V) =>\n        (\u2200 i j, p (some (i,j)) \u2208 C \u2194 \u03c3 i = j) \u2227\n        (p none \u2208 C \u2194 Equiv.Perm.sign \u03c3 = -1)\n      (\u2200 C, sel C \u2192 \u2203 \u03c3, reads C \u03c3) \u2227 \u2200 \u03c3 : Equiv.Perm V, \u2203 C, sel C \u2227 reads C \u03c3\n  (host false \u2192 n.factorial \u2264 2^(d+k)) \u2227\n    (2^E * n.factorial \u2264 2^(d+k) \u2192 host true)"   # L-pcx-562's statement (#66822)
STOP = {"let", "fun", "Nat", "Finset", "Fin", "by", "theorem", "letI", "Decidable", "Prop", "Q", "Classical.propDecidable",
        "PEqualNP.Outside", "x", "y", "i", "j", "e", "C", "B", "S", "n", "k", "d", "true", "false"}

def git(clone, *a, inp=None):
    return subprocess.run(["git", "-C", clone, *a], input=inp, capture_output=True, text=True).stdout

def statement(src, name):
    m = re.search(r"^theorem PEqualNP\.Outside\.%s\b(.*?):= by" % name, src, re.M | re.S)
    return m.group(1) if m else ""

def toks(s): return [t for t in TOK.findall(s) if t not in STOP]

def corpus(clone, prefix):
    names = [l.split("/")[-1][:-5] for l in git(clone, "ls-tree", "--name-only", "upstream/main", D).split() if l.split("/")[-1].startswith(prefix)]
    blob = subprocess.run(["git", "-C", clone, "cat-file", "--batch"], capture_output=True,
                          input="".join("upstream/main:%s%s.lean\n" % (D, n) for n in names).encode()).stdout
    out, i = {}, 0
    for n in names:   # --batch: "<sha> blob <size>\n<content>\n", sizes in bytes
        h = blob.index(b"\n", i); size = int(blob[i:h].split()[2]); body = blob[h + 1:h + 1 + size].decode(errors="ignore")
        i = h + 1 + size + 1; out[n] = (statement(body, n), size)
    return out

def rank(st, docs, n, skip):   # cosine over IDF-weighted, log-scaled token counts
    df = Counter(t for s, _ in docs.values() for t in set(toks(s))); N = len(docs) or 1
    idf = {t: math.log(N / c) for t, c in df.items()}
    vec = lambda s: {t: (1 + math.log(k)) * idf.get(t, 1) for t, k in Counter(toks(s)).items()}
    norm = lambda v: math.sqrt(sum(x * x for x in v.values())) or 1
    q = vec(st); nq = norm(q); out = []
    for name, (s, size) in docs.items():
        if name == skip or not s: continue
        d = vec(s); out.append((sum(w * d.get(t, 0) for t, w in q.items()) / (nq * norm(d)), name, size))
    return sorted(out, reverse=True)[:n]

def prs(clone, prefix):   # one history walk for every file (~10 s); `git log -1 -- <file>` costs ~9 s per file
    out, subj = {}, None
    for l in git(clone, "log", "--format=@%s", "--name-only", "upstream/main", "--", D + prefix + "*").split("\n"):
        if l.startswith("@"): subj = l
        elif l.startswith(D):
            n = l[len(D):-5]
            if n not in out: m = re.search(r"\(#(\d+)\)", subj or ""); out[n] = "#" + m.group(1) if m else "?"
    return out

def main():
    a = sys.argv[1:]; clone = a[a.index("--clone") + 1] if "--clone" in a else os.path.join(HERE, "..", "..", "pequalnp-proofs")
    n = int(a[a.index("-n") + 1]) if "-n" in a else 12; prefix = a[a.index("--prefix") + 1] if "--prefix" in a else "L_pcx_"
    if a[:1] == ["--demo"]:   # 562's statement must rank both merged halves (553, 566) in its top 12
        st = DEMO562   # the lease statement (562 itself is not merged)
        hits = {nm for _, nm, _ in rank(st, corpus(clone, prefix), 12, "L_pcx_562")}
        ok = {"L_pcx_553", "L_pcx_566"} <= hits; print("pcx_sibling_find demo", "ok" if ok else "FAILED: %s" % sorted(hits)); sys.exit(0 if ok else 1)
    g = json.load(open(a[0]))["gap"]; me = g["id"].replace("-", "_"); pr = prs(clone, prefix)
    print("# merged statements closest to %s (a glue may take one per side: read their main theorems)" % g["id"])
    for sc, nm, size in rank(g["statement"], corpus(clone, prefix), n, me): print("%.2f  %s%s.lean  %s  %d bytes" % (sc, D, nm, pr.get(nm, "?"), size))

if __name__ == "__main__":
    main()

# board.cand -> round robin across families, each newest/best first (col 4 sort key when present, else points).
# famcold.tsv "<fam> <until epoch> <max id when cold>": a cold family is left out until board.cand shows one of its ids
# above that max (fresh batch: FAMILY-WARM new-id) or until expires (FAMILY-WARM timeout). Orchestrator 2026-11-30 16:5x.
import sys, time, re, collections
cand, cold = sys.argv[1], sys.argv[2]
now = time.time()
def num(i):
    m = re.search(r"(\d+)$", i); return int(m.group(1)) if m else 0
rows = [l.split() for l in open(cand) if len(l.split()) >= 3]
fmax = collections.defaultdict(int)
for p in rows: fmax[p[2]] = max(fmax[p[2]], num(p[0]))
ent = {}
try:
    for l in open(cold):
        f = l.split()
        if len(f) >= 2: ent[f[0]] = (float(f[1]), int(f[2]) if len(f) > 2 else 0)
except OSError: pass
# warmmax.tsv "<fam> <max id>": a family warmed by timeout only feeds board.box ids above that max (Orchestrator 18:07)
WM = cold.replace("famcold.tsv", "warmmax.tsv"); wm = {}
try:
    for l in open(WM):
        f = l.split()
        if len(f) == 2: wm[f[0]] = int(f[1])
except OSError: pass
skip, keep = set(), []
NP = cold.replace("famcold.tsv", "newprobe.tsv"); npro = {}
try:
    for l in open(NP):
        f = l.split()
        if len(f) == 2: npro[f[0]] = int(f[1])
except OSError: pass
for fam, (until, mx) in ent.items():
    if fmax.get(fam, 0) > mx and mx > 0:
        print("FAMILY-WARM %s %s new-id (%d > %d)" % (time.strftime("%H:%M:%S", time.gmtime()), fam, fmax[fam], mx)); wm[fam] = mx; npro[fam] = mx   # new-id probe (board_loop): at most 2 new ids tried; old ids stay probe-limited (board_loop FAMILY-PROBE), new ones flow
    elif until <= now:
        print("FAMILY-WARM %s %s timeout" % (time.strftime("%H:%M:%S", time.gmtime()), fam)); wm[fam] = mx
    else:
        skip.add(fam); keep.append("%s %d %d\n" % (fam, until, mx))
open(cold, "w").writelines(keep)
# wm entries stay until board_loop's probe finds an old id free (Orchestrator 2026-12-01 19:xx: probe-2 rule)
if cold != "/dev/null": open(NP, "w").writelines("%s %d\n" % kv for kv in npro.items())
if cold != "/dev/null": open(WM, "w").writelines("%s %d\n" % kv for kv in wm.items())
by = collections.OrderedDict()
for p in rows:
    if p[2] in skip: continue
    k = float(p[3]) if len(p) > 3 else float(p[1])
    by.setdefault(p[2], []).append((k, " ".join(p) + "\n"))
lists = [sorted(v, key=lambda x: -x[0]) for v in by.values()]
lists.sort(key=lambda v: -v[0][0])
out = []
while any(lists):
    for v in lists:
        if v: out.append(v.pop(0)[1])
open(cand, "w").writelines(out)

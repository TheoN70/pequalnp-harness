# stdin: board_watch lines "<id> <pts> <fam>" (best points first); argv[1]: board.json; argv[2]: "trickle" or "all".
# trickle: two-lit only (monotone; signed with k >= 12). all: every covered family, signed two-lit still k >= 12 (Orchestrator 20:45).
import json, re, sys
t = {g.get("id"): g.get("title", "") for g in json.load(open(sys.argv[1])).get("gaps", [])}
mode = sys.argv[2] if len(sys.argv) > 2 else "trickle"
lines = sys.stdin.readlines()
# side-table "an" first (Orchestrator 2026-11-29 12:50: they pay; 6x6 "no" are mostly false and their twins gone)
lines.sort(key=lambda l: 0 if l.split()[2:3] == ["side-table"] else 1)
# value6 ramp (Orchestrator 2026-11-29 19:3x): value first; M = 12 skipped; at most 6 held until the first value
# AUTO-SUBMITTED, then 12 while the box is down, all free slots once box.up is fresh.
import glob, os, time
L = os.path.join(os.path.dirname(os.path.abspath(sys.argv[1])))
vm = {}
try:
    for r in open(os.path.join(L, "value6_k.tsv")):
        f = r.split()
        if len(f) >= 3 and f[1] == "sol":
            vm[f[0]] = f[2]
except OSError:
    pass
def is_value(i):
    try:
        return "and none smaller" in json.load(open(os.path.join(L, i + ".json")))["gap"]["title"]
    except Exception:
        return False
held = [open(b).read().strip() for b in glob.glob(os.path.join(L, "busy-*"))]
vheld = sum(1 for i in held if i and is_value(i))
sub = False
try:
    for r in open(os.path.join(L, "events.log")):
        if " AUTO-SUBMITTED " in r and is_value(r.split()[3]):
            sub = True; break
except OSError:
    pass
try:
    boxup = time.time() - os.path.getmtime(os.path.join(L, "box.up")) < 120
except OSError:
    boxup = False
vcap = 99 if (sub and boxup) else 12 if sub else 6
vleft = max(0, vcap - vheld)
def tbl(i):
    try:
        m = re.search(r"table (\d+)", json.load(open(os.path.join(L, i + ".json")))["gap"]["title"]); return m.group(1) if m else ""
    except Exception:
        return ""
t2m = {}
try:
    for r in open(os.path.join(L, "table2_m.tsv")):
        f = r.split()
        if len(f) >= 2: t2m[f[0]] = f[1]
except OSError:
    pass
def t2key(title):
    m = re.search(r"table (\d+) \* 2\^32 \+ (\d+)", title)
    return str(int(m.group(1)) * 2**32 + int(m.group(2))) if m else None
def is_t2m12(i):
    try:
        return t2m.get(t2key(json.load(open(os.path.join(L, i + ".json")))["gap"]["title"])) in ("12", "14")
    except Exception:
        return False
m12left = 0 if any(i and (vm.get(tbl(i)) == "12" or is_t2m12(i)) for i in held) else 1   # one M = 12 across value + Table 2 (Orchestrator 3152b95)
def vok(line):
    global vleft
    p = line.split()
    m = re.search(r"table (\d+)", t.get(p[0], ""))
    if not m or vleft <= 0:
        return False
    if vm.get(m.group(1)) == "12":   # Orchestrator 2026-11-29 ~20:1x (3eb8efc): one M = 12 held at most, only when
        global m12left               # no M <= 11 value unit is offerable or the box is up; ranked after side-table (pts 0)
        if m12left <= 0 or not boxup:   # Orchestrator ~22:1x: M = 12 only while the box is up
            return False
        m12left -= 1
        return "m12"
    vleft -= 1
    return True
_v7 = sorted((int(re.search(r"(\d+)$", l.split()[0]).group(1)), l.split()[0]) for l in lines
             if l.split()[2:3] == ["value7"] and re.search(r"(\d+)$", l.split()[0]))
v7new = {i for _, i in _v7[-300:]}   # newest 300 of the value7 units board_watch offers
def _m(line):
    m = re.search(r"table (\d+)", t.get(line.split()[0], "")); return vm.get(m.group(1)) if m else None
small_offered = any(l.split()[2:3] == ["value6"] and _m(l) != "12" for l in lines)
lines.sort(key=lambda l: 0 if l.split()[2:3] == ["value6"] and _m(l) != "12" else 1)
lines.sort(key=lambda l: 0 if l.split()[2:3] == ["value7"] else 1)   # Orchestrator 2026-11-30: value7 first (family name per Harness2's board_watch line)
m12out = []
for line in lines:
    if line.split()[2:3] == ["value6"]:
        r = vok(line)
        if r == "m12":
            p = line.split(); m12out.append(f"{p[0]} {p[1]} {p[2]} 0\n")   # pts 0: board_loop's points sort puts it after side-table
        elif r:
            print(line, end="")
        continue
    p = line.split()
    if len(p) < 3:
        continue
    if p[2] == "table2" and t2m.get(t2key(t.get(p[0], ""))) in ("12", "14"):   # M = 12 Table 2: shared one-at-a-time, box up only, last (pts 0)
        if m12left > 0 and boxup and mode == "all":
            m12left -= 1; m12out.append(f"{p[0]} {p[1]} {p[2]} 0\n")
        continue
    s = t.get(p[0], "")
    if p[2] == "table2-7":   # Harness4 330b610: Table 2 on 7 inputs, offered only with a kept witness; newest id first (col 4 = sort key)
        n = re.search(r"(\d+)$", p[0])
        print("%s %s %s %s" % (p[0], p[1], p[2], n.group(1) if n else p[1])); continue
    if p[2] in ("value6pre", "table-upper", "twonot"):   # table-upper: Harness2 2026-12-03 (table_upper_gen, ~120 units, ~30 pts): same, newest id first   # pre-built value6 file (Orchestrator 2026-12-02, copy foudress): no ramp cap, newest id first (col 4 = id number, board_loop sorts on it)
        n = re.search(r"(\d+)$", p[0]); print("%s %s %s %s" % (p[0], p[1], p[2], n.group(1) if n else p[1])); continue
    if p[2] in ("shape", "notsave", "side-not", "value-rep", "value-rep-andor", "value-rep-not", "hull"):   # hull: Harness2 2026-12-01 (hull_gen, both sides)   # notsave: Harness4 50be9ee. side-not: Harness2 (Side-five AND/OR/NOT, autosolve rep route). family_react (Harness4 cbd4fdc): title key whose sample autosolve submitted
        print(line, end=""); continue
    if p[2] == "value7" and p[0] not in v7new:   # Orchestrator 2026-11-30: >50% PR-open share -> only the newest ~300 offerable value7
        continue
    if p[2] == "value7":   # Harness2 3b7aef5: offer value7 in trickle mode too
        # Orchestrator 2026-11-30 15:3x: newest id first (older ones are taken by others first); column 4 carries the id number as a
        # sort key (board_loop sorts on col 4 when present, else col 2) (value7 stays ahead of the ~30-pt families)
        n = re.search(r"(\d+)$", p[0])
        print("%s %s %s %s" % (p[0], p[1], p[2], n.group(1) if n else p[1])); continue   # col 4 = sort key only; col 2 keeps the desk points
    if p[2] == "side-table-no" and s.startswith("Side-six"):
        continue
    if p[2] in ("two-lit", "two-lit-not"):
        if "AND/OR/NOT" in s:
            m = re.search(r"at most (\d+) gates", s)
            if not (m and int(m.group(1)) >= 12):
                continue
        print(line, end="")
    elif mode == "all" and p[2] != "onenot-pos":   # onenot-pos dropped (Orchestrator 21:06: every offered one was M >= 16)
        print(line, end="")
print("".join(m12out), end="")

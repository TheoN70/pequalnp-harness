#!/usr/bin/env python3
"""board_watch.py: offerable desk/board units of families autosolve covers, best points first (read-only, stdlib).

usage: curl -s https://pequalnp.com/desk/board | python3 -I board_watch.py [--soon] [--max N]
       python3 -I board_watch.py --demo
Prints `<id> <points> <family>` per unit: offerable, title in FAMILIES, no line in master/verdicts.txt, not in a
busy-* file. --soon also lists not-offerable ones whose frees_at is within 10 min (marked `soon`).
Master (owner OK 2026-11-28: desk/board at most once a minute): every 60 s curl | board_watch, then
`grab.sh --unit <id> auto<k>` onto free auto slots, at most 10 a minute.
Titles are the desk's (statements are not on the board); autosolve still checks the statement and exits 3 when its
shape is not covered. Table 2 is listed although its title does not show M: autosolve covers M = 11-13 and exits 3 at once otherwise.
"""
import datetime, glob, json, os, re, sys, time

HERE = os.path.dirname(os.path.realpath(__file__))
LEASES = os.path.join(HERE, "..", "master", "leases")
VERDICTS = os.path.join(HERE, "..", "master", "verdicts.txt")
FAMILIES = [   # (family, title regex): autosolve.sh / autosolve.py routes, from the titles of our leases (2026-11-28)
    ("two-lit-not", r"^The two-lit function of the graph H on \d+ points.* AND/OR/NOT circuit"),   # signed: autosolve often times out
    ("two-lit", r"^The two-lit function of the graph H on \d+ points"),
    ("one-a-side", r"^One-a-side promise: the \d+ by \d+ bipartite graph with mask \d+ has a fan-in-two AND/OR circuit"),
    ("one-a-side", r"graph with mask \d+ is represented on the one-a-side promise by an AND/OR circuit"),
    ("rep-table", r"^Table \d+a, \d+ by \d+, mask \d+: represented by an AND/OR circuit"),
    ("onenot-pos", r"^At fan-in two, one NOT gate saves nothing on edges"),
    ("edge-upper", r"^An AND/OR(/NOT)? circuit of fan-in at most two with at most \d+ gates computes the edge function"),
    ("table2", r"^Table 2: for the monotone six-input f"),   # sol_gen / sol13_gen: M = 11-13 only, else autosolve exits 3 at once
    ("three-out", r"^(On five input bits, three|Three) ordered outputs"),
    ("side-prog", r"^Side-five table \d+: no program of at most 6 union and intersection gates"),   # side_prog_gen: k = 6 only
    ("side-table", r"^Side-(five|six) table \d+: an AND/OR circuit of at most \d+ gates"),   # 2026-11-29 wave: prove side
    ("side-table-no", r"^Side-(five|six) table \d+: no AND/OR circuit of at most \d+ gates"),
    ("value6", r"^The six-input function with table \d+ has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller"),   # kind value: only tables value6_cache.py measured "ok" (k <= 8, file fits)   # a circuit = false (exit 4, the "an" twin is leased); none at k on 5x5 = proved by side_refute
]

def family(title):
    return next((f for f, p in FAMILIES if re.search(p, title or "")), None)

def held():
    ids = set()
    for f in glob.glob(os.path.join(LEASES, "busy-*")):
        try: ids.add(open(f).read().strip())
        except OSError: pass
    try: ids |= {l.split()[0] for l in open(VERDICTS) if l.strip()}
    except OSError: pass
    try:   # already tried by us (Master 2026-11-28: 52642, 52312, 52200 released out_of_time, no verdict line)
        ids |= set(re.findall(r"^\S+ (?:RELEASED|AUTO-RELEASED|AUTO-FAIL|SKIPPED\S*) \S+ (L-[a-z]+-\d+)", open(os.path.join(LEASES, "events.log")).read(), re.M))
    except OSError: pass
    return ids

def epoch(x):   # frees_at: ISO "2026-11-28T19:50:38.102Z" (or a number)
    if isinstance(x, (int, float)): return x
    try: return datetime.datetime.strptime(x[:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=datetime.timezone.utc).timestamp()
    except (TypeError, ValueError): return None

def value6_ok():   # tables whose file value6_gen.py writes (value6_cache.py, lease-free; Orchestrator 2026-11-29: 64 value units
    # leased in 17 min with no route, all released): any other value6 unit is never offered
    last = {}   # the last line of a table wins (value6_cache measures v1 lines again)
    try:
        for l in open(os.path.join(LEASES, "value6_k.tsv")):
            t = l.split()
            if len(t) >= 3: last[t[0]] = (t[1], t[2])
    except OSError: return set()
    return {t for t, (v, k) in last.items() if v == "ok" or (v == "sol" and k.isdigit() and int(k) <= 12)}   # sol M = 12: roots in 8 parts, ~11 GB   # ok: value6_gen (k <= 8); sol: sol_gen --value (monotone, k = M <= 12)

def pick(board, skip, soon=False, now=None, vok=None):
    now = now or time.time(); out = []; vok = value6_ok() if vok is None else vok
    for g in board.get("gaps") or []:
        f = family(g.get("title")); gid = g.get("id", "")
        if not f or gid in skip or not re.fullmatch(r"L-[a-z]+-\d+", gid): continue
        if f == "value6" and re.search(r"table (\d+)", g["title"])[1] not in vok: continue
        if g.get("offerable") is True: tag = f
        elif soon and epoch(g.get("frees_at")) is not None and 0 <= epoch(g.get("frees_at")) - now <= 600: tag = f + " soon"
        else: continue
        out.append((g.get("points") or 0, gid, tag))
    return sorted(out, key=lambda r: (-r[0], r[1]))

def demo():
    b = {"gaps": [
        {"id": "L-meta-1", "title": "One-a-side promise: the 4 by 6 bipartite graph with mask 9 has a fan-in-two AND/OR circuit of at most 12 gates", "points": 40, "offerable": True},
        {"id": "L-meta-2", "title": "The two-lit function of the graph H on 6 points with mask 5 on shared wires has an AND/OR/NOT circuit of fan-in two with at most 9 gates", "points": 60, "offerable": True},
        {"id": "L-meta-3", "title": "It is false that: At fan-in two, one NOT gate saves nothing on edges 0-1", "points": 90, "offerable": True},
        {"id": "L-meta-4", "title": "At fan-in two, one NOT gate saves nothing on edges 0-1 2-3", "points": 30, "offerable": False, "frees_at": "1970-01-01T00:21:40.000Z"},
        {"id": "L-meta-5", "title": "At fan-in two, one NOT gate saves nothing on edges 0-1", "points": 50, "offerable": True},
        {"id": "L-meta-6", "title": "The 5 by 5 graph with mask 7 is represented on the one-a-side promise by an AND/OR/NOT circuit of fan-in two with at most 8 gates", "points": 70, "offerable": True},
        {"id": "L-meta-8", "title": "The six-input function with table 12885295103 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 105, "offerable": True},
        {"id": "L-meta-9", "title": "The six-input function with table 16755827685242472576 has an AND/OR/NOT circuit of fan-in two with at most VALUE gates, and none smaller", "points": 134, "offerable": True},
        {"id": "L-meta-7", "title": "Table 2: for the monotone six-input f with table 1 * 2^32 + 3: each AND/OR/NOT circuit ...", "points": 80, "offerable": True}]}
    r = pick(b, {"L-meta-5"}, soon=True, now=1000, vok={"12885295103"})   # 77161's table (k >= 9) not in the cache: never offered
    assert [x[1] for x in r] == ["L-meta-8", "L-meta-7", "L-meta-2", "L-meta-1", "L-meta-4"], r
    assert r[4][2] == "onenot-pos soon" and r[1][2] == "table2" and r[0][2] == "value6"
    assert "L-meta-9" not in [x[1] for x in pick(b, set(), vok=set())] and "L-meta-8" not in [x[1] for x in pick(b, set(), vok=set())]
    print("board_watch demo ok")

if __name__ == "__main__":
    a = sys.argv[1:]
    if "--demo" in a: demo(); sys.exit(0)
    rows = pick(json.load(sys.stdin), held(), "--soon" in a)
    for p, gid, tag in rows[:int(a[a.index("--max") + 1]) if "--max" in a else None]:
        print(gid, p, tag)

#!/usr/bin/env python3
"""family_react.py: the fleet's 24/7 reaction to a new family (owner's order 2, Master's design, 2026-11-30). One tick per
call; Master's board loop calls it once a minute, after it saves board.json:
  python3 -I fleet-tools/family_react.py            one tick (state in master/leases/react.state)
  python3 -I fleet-tools/family_react.py --demo     a fake alert through a fake grab / desk / events.log
A tick does one of:
  1. a sample in flight (the unit held in slot `react`): read its outcome in events.log.
     AUTO-SUBMITTED (grab.sh's autosolve proved, checked and submitted it): the family's title key and the ROUTE line of its
       auto log go to master/leases/shape_ok.tsv (`<key>\t<route>\tok\t<id>\t<utc>`); board_watch.py then offers the rest
       of the family (family "shape") with no new board_watch line; alerts.log: "react-covered".
     AUTO-FAIL rc=N (slot react is keep-mode: grab keeps the unit): released out_of_time (rc 4: statement_seems_false;
       rc 5: autosolve already released it) with a stamped verdict line, busy-react emptied, AUTO-RELEASED in events.log;
       alerts.log: "react-uncovered" with the ROUTE line (the next Harness starts from the shape). Past REACT_MAX_H (2 h)
       with no outcome: the same release.
  2. else a family-alerts.log line not seen: its title key -> the offerable unit of that key with the most points in
     board.json (not held, no verdict, not tried), leased by `grab.sh --unit <id> react` (Master's tool, the lease rule).
  3. circuit breaker: a shape_ok key whose units failed >= 3 times since it was added and more often than they were
     submitted is marked `bad` (board_watch stops offering it); alerts.log: "react-shape-bad".
Exit 0 always (a tick never stops the loop); REACT=0 in the environment: nothing.
"""
import json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.realpath(__file__)); sys.path.insert(0, HERE)
from template_find import title_key

L = os.environ.get("REACT_LEASES") or os.path.join(HERE, "..", "master", "leases")
GRAB = os.environ.get("REACT_GRAB") or os.path.join(HERE, "..", "master", "grab.sh")
DESK = os.environ.get("DESK", "https://pequalnp.com/desk")
SLOT = "react"
now = lambda: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
P = lambda *a: os.path.join(L, *a)

def alert(kind, text):
    open(P("alerts.log"), "a").write("%s %s %s\n" % (now(), kind, text)); print(kind, text)

def ev(text): open(P("events.log"), "a").write("%s %s\n" % (time.strftime("%H:%M:%S", time.gmtime()), text))

def load_state():
    try: return json.load(open(P("react.state")))
    except (OSError, ValueError): return None

def save_state(s):
    open(P("react.state.tmp"), "w").write(json.dumps(s)); os.replace(P("react.state.tmp"), P("react.state"))

def alert_lines():
    try: return [l.rstrip("\n") for l in open(P("family-alerts.log")) if l.strip()]
    except OSError: return []

def route_of(i):
    try: m = re.search(r"^ROUTE .*$", open(P("auto-%s.log" % i), errors="replace").read(), re.M)
    except OSError: m = None
    return m[0] if m else "ROUTE ? (no ROUTE line in auto-%s.log)" % i

def outcome(i, since):   # last AUTO-SUBMITTED / AUTO-FAIL / BEAT-END for i after the LEASED line we wrote at `since`
    try: lines = open(P("events.log"), errors="replace").read().splitlines()
    except OSError: return None
    seen, out = False, None
    for l in lines[since:]:
        f = l.split()
        if len(f) < 4 or f[3] != i: continue
        if f[1] == "LEASED": seen = True
        if f[1] in ("AUTO-SUBMITTED", "AUTO-FAIL", "BEAT-END", "BEAT-WITHDRAWN", "AUTO-RELEASED"): out = (f[1], l)
    return out

def tried():
    ids = set()
    for f in os.listdir(L):
        if f.startswith("busy-"):
            try: ids.add(open(P(f)).read().strip())
            except OSError: pass
    try: ids |= {l.split()[0] for l in open(P("..", "verdicts.txt")) if l.strip()}
    except OSError: pass
    try: ids |= set(re.findall(r"^\S+ (?:LEASED|AUTO-SUBMITTED|RELEASED|AUTO-RELEASED|AUTO-FAIL|SKIPPED\S*) \S+ (L-[a-z]+-\d+)", open(P("events.log"), errors="replace").read(), re.M))
    except OSError: pass
    return ids

def neg_cache():   # board_loop's "<id> <until epoch, 0 = for good>": units known to be taken
    out = set()
    try:
        for l in open(P("board", "neg_cache.tsv")):
            f = l.split()
            if len(f) >= 2 and (f[1] == "0" or float(f[1]) > time.time()): out.add(f[0])
    except (OSError, ValueError): pass
    return out

def skip_families():
    """the collector's SKIP_FAMILIES regex: env, else master/fleet/fleet.env (what fleet_up.sh starts it with); "" = none"""
    if "SKIP_FAMILIES" in os.environ: return os.environ["SKIP_FAMILIES"]
    try:
        for l in open(os.path.join(HERE, "..", "master", "fleet", "fleet.env")):
            m = re.match(r"\s*export SKIP_FAMILIES=(['\"]?)(.*)\1\s*$", l)
            if m: return m[2]
    except OSError: pass
    return "One-a-side promise"   # grab.sh's default

def skipped(key):
    """a title of this key on the board matches SKIP_FAMILIES: grab would release every lease (Orchestrator 2026-12-01: 5 SKIPPED-FAMILY)"""
    rx = skip_families()
    if not rx: return False
    try: gaps = json.load(open(P("board.json"))).get("gaps") or []
    except (OSError, ValueError): return False
    return any(title_key(g.get("title") or "") == key and re.search(rx, g.get("title") or "") for g in gaps)

def sample(key, also=()):
    try: gaps = json.load(open(P("board.json"))).get("gaps") or []
    except (OSError, ValueError): return None
    skip = tried() | neg_cache() | set(also)
    c = [(int(g.get("points") or 0), g["id"]) for g in gaps if g.get("offerable") is True and title_key(g.get("title") or "") == key
         and g.get("id") not in skip and re.fullmatch(r"L-[a-z]+-\d+", g.get("id") or "")]
    return max(c)[1] if c else None

def release(i, rc):
    try: lease = json.load(open(P(i + ".json")))["lease"]["id"]
    except (OSError, ValueError, KeyError): lease = None
    why = "statement_seems_false" if rc == 4 else "out_of_time"
    if rc != 5 and lease and re.fullmatch(r"[0-9a-f-]{36}", lease):
        subprocess.run(["curl", "-sS", "--max-time", "20", "-X", "POST", "%s/release?lease=%s&reason=%s" % (DESK, lease, why)], capture_output=True)
    if rc != 5:
        open(P("..", "verdicts.txt"), "a").write("%s %s @%d\n" % (i, why, int(time.time())) if why == "out_of_time" else "%s %s\n" % (i, why))
    try:
        if open(P("busy-" + SLOT)).read().strip() == i: os.remove(P("busy-" + SLOT))
    except OSError: pass
    ev("AUTO-RELEASED %s %s %s (family_react sample, rc=%s)" % (SLOT, i, why if rc != 5 else "on-main", rc))
    return why

def shape_rows():
    try: return [l.rstrip("\n").split("\t") for l in open(P("shape_ok.tsv")) if l.count("\t") >= 4]
    except OSError: return []

def breaker():
    rows = shape_rows()
    if not rows: return
    last = {}
    for r in rows: last[r[0]] = r
    try: lines = open(P("events.log"), errors="replace").read().splitlines()
    except OSError: return
    titles = {}
    def key_of(i):
        if i not in titles:
            try: titles[i] = title_key(json.load(open(P(i + ".json")))["gap"]["title"])
            except Exception: titles[i] = None
        return titles[i]
    start = {}   # count only after the sample's own AUTO-SUBMITTED line (the failures that raised the alert came before)
    for j, l in enumerate(lines):
        f = l.split()
        if len(f) >= 4 and f[1] == "AUTO-SUBMITTED" and f[2] == SLOT:
            for k, r in last.items():
                if r[2] == "ok" and r[3] == f[3]: start[k] = j
    cnt = {}
    for j, l in enumerate(lines):
        f = l.split()
        if len(f) < 4 or f[1] not in ("AUTO-SUBMITTED", "AUTO-FAIL") or f[2] == SLOT: continue
        k = key_of(f[3])
        if k in start and j > start[k]: c = cnt.setdefault(k, [0, 0]); c[0 if f[1] == "AUTO-SUBMITTED" else 1] += 1
    for k, (ok, bad) in cnt.items():
        if bad >= 3 and bad > ok:
            open(P("shape_ok.tsv"), "a").write("%s\t%s\tbad\t-\t%s\n" % (k, last[k][1], now()))
            alert("react-shape-bad", "%s: %d failed, %d submitted since it was covered; board_watch stops offering it" % (k, bad, ok))

def tick():
    if os.environ.get("REACT", "1") == "0": return
    s = load_state()
    if s is None:   # first run: older alerts were handled by hand
        save_state({"done": alert_lines(), "cur": None}); print("react: started, %d older alerts marked done" % len(alert_lines())); return
    breaker()
    cur = s.get("cur")
    if cur:
        o = outcome(cur["id"], cur.get("since", 0))
        held = os.path.exists(P("busy-" + SLOT)) and open(P("busy-" + SLOT)).read().strip() == cur["id"]
        if o and o[0] == "AUTO-SUBMITTED":
            r = route_of(cur["id"])
            open(P("shape_ok.tsv"), "a").write("%s\t%s\tok\t%s\t%s\n" % (cur["key"], r, cur["id"], now()))
            alert("react-covered", "%s: sample %s submitted by autosolve (%s); board_watch now offers the family as 'shape'" % (cur["key"], cur["id"], r))
            s["cur"] = None
        elif o and o[0] == "AUTO-FAIL" and held:
            rc = int((re.search(r"rc=(\d+)", o[1]) or [0, 0])[1])
            why = release(cur["id"], rc)
            alert("react-uncovered", "%s: sample %s failed rc=%d, released %s; %s" % (cur["key"], cur["id"], rc, why, route_of(cur["id"])))
            s["cur"] = None
        elif not held and o:   # beat ended / withdrawn / released elsewhere
            alert("react-uncovered", "%s: sample %s left slot react (%s); %s" % (cur["key"], cur["id"], o[0], route_of(cur["id"])))
            s["cur"] = None
        elif time.time() - cur["t0"] > float(os.environ.get("REACT_MAX_H", "2")) * 3600:
            why = release(cur["id"], 2) if held else "-"
            alert("react-uncovered", "%s: sample %s no outcome in %s h, released %s; %s" % (cur["key"], cur["id"], os.environ.get("REACT_MAX_H", "2"), why, route_of(cur["id"])))
            s["cur"] = None
        save_state(s)
        if s["cur"]: return
    if os.path.exists(P("busy-" + SLOT)) and open(P("busy-" + SLOT)).read().strip(): return   # someone else's unit in react: wait
    for line in alert_lines():
        if line in s["done"]: continue
        s["done"].append(line); save_state(s)
        f = line.split("\t")
        if len(f) < 3: continue
        key = f[2].strip(); refused = []; rids = []
        if skipped(key): alert("react-skip", "%s (SKIP_FAMILIES)" % key); continue
        for _ in range(int(os.environ.get("REACT_TRIES", "5"))):   # a PR already open / passed: try the next id (Master 2026-11-30, 114369)
            i = sample(key, rids)
            if not i: break
            try: nlines = sum(1 for _ in open(P("events.log"), errors="replace"))
            except OSError: nlines = 0
            r = subprocess.run(["bash", GRAB, "--unit", i, SLOT], capture_output=True, text=True)
            out = (r.stdout + r.stderr).strip().splitlines()[-1:] or ["?"]
            if r.returncode == 0 and "leased" in out[0]:
                s["cur"] = {"key": key, "id": i, "t0": time.time(), "since": nlines}; save_state(s)
                alert("react-sample", "%s: %s leased into slot react, autosolve running" % (key, i)); return
            refused.append("%s (%s)" % (i, out[0][:100])); rids.append(i)
            if os.path.exists(P("busy-" + SLOT)) and open(P("busy-" + SLOT)).read().strip(): break
        if not refused: alert("react-none", "%s: no offerable untried unit on the board" % key); continue
        alert("react-none", "%s: %d tried, none leased: %s" % (key, len(refused), "; ".join(refused)[:400]))
    save_state(s)

def demo():
    import tempfile, shutil
    d = tempfile.mkdtemp(); os.makedirs(os.path.join(d, "leases")); Ld = os.path.join(d, "leases")
    g = os.path.join(d, "grab.sh")   # fake grab: lease = write busy-react + LEASED; the "autosolve" outcome is written by the demo
    open(g, "w").write('#!/bin/bash\nL=%s; [ "$2" = L-meta-70 ] && { echo "$2: another handle\'s PR is open: released"; exit 4; }; echo "$2" > $L/busy-$3; echo \'{"gap":{"title":"Fresh family 7 of 9"},"lease":{"id":"x"}}\' > $L/$2.json\n'
                       'echo "$(date -u +%%T) LEASED $3 $2 $L/$2.json" >> $L/events.log; echo "leased $2 for $3"\n' % Ld)
    os.environ.update(REACT_LEASES=Ld, REACT_GRAB=g, DESK="http://127.0.0.1:9")
    global L, GRAB, DESK; L, GRAB, DESK = Ld, g, "http://127.0.0.1:9"
    open(P("events.log"), "w").write(""); open(P("family-alerts.log"), "w").write("2026-11-29T00:00:00Z\told\tOld family N\te.g. L-meta-1\n")
    board = {"gaps": [{"id": "L-meta-50", "title": "Fresh family 3 of 4", "points": 40, "offerable": True},
                      {"id": "L-meta-51", "title": "Fresh family 5 of 6", "points": 90, "offerable": True},
                      {"id": "L-meta-52", "title": "Fresh family 1 of 1", "points": 99, "offerable": False}]}
    json.dump(board, open(P("board.json"), "w"))
    tick(); assert load_state()["done"] and load_state()["cur"] is None   # first run: the old alert is not replayed
    open(P("family-alerts.log"), "a").write("2026-11-30T09:00:00Z\tboard: 2 offerable\tFresh family N of N\te.g. L-meta-50\n")
    tick(); c = load_state()["cur"]; assert c and c["id"] == "L-meta-51", c   # the most points among offerable ones
    tick(); assert load_state()["cur"]                                         # no outcome yet: still waiting
    open(P("auto-L-meta-51.log"), "w").write("autosolve start\nROUTE upper n=3 table=formula bound=le k=4 basis=andornot extra=-\n")
    open(P("events.log"), "a").write("09:01:00 AUTO-SUBMITTED react L-meta-51\n"); os.remove(P("busy-react"))
    tick(); assert load_state()["cur"] is None
    rows = shape_rows(); assert rows[-1][0] == "Fresh family N of N" and rows[-1][2] == "ok" and rows[-1][1].startswith("ROUTE upper")
    open(P("family-alerts.log"), "a").write("2026-11-30T10:00:00Z\tboard: 1\tFresh family N of N\te.g. L-meta-50\n")
    tick(); assert load_state()["cur"]["id"] == "L-meta-50"                   # 51 tried: the next one
    open(P("events.log"), "a").write("10:05:00 AUTO-FAIL react L-meta-50 rc=3 (log leases/auto-L-meta-50.log)\n")
    tick(); assert load_state()["cur"] is None and not os.path.exists(P("busy-react"))
    v = open(os.path.join(d, "verdicts.txt")).read(); assert re.search(r"^L-meta-50 out_of_time @\d+$", v, re.M), v
    a = open(P("alerts.log")).read(); assert "react-covered" in a and "react-uncovered" in a and "ROUTE ?" in a
    for j in range(3):   # breaker: 3 shape units fail after the key was covered
        json.dump({"gap": {"title": "Fresh family %d of 2" % j}}, open(P("L-meta-6%d.json" % j), "w"))
        open(P("events.log"), "a").write("11:0%d:00 AUTO-FAIL auto1 L-meta-6%d rc=2\n" % (j, j))
    tick(); assert shape_rows()[-1][2] == "bad"
    board["gaps"] += [{"id": "L-meta-70", "title": "Other family 1", "points": 80, "offerable": True},   # refused (PR open): the next id
                      {"id": "L-meta-71", "title": "Other family 2", "points": 70, "offerable": True},
                      {"id": "L-meta-72", "title": "Other family 3", "points": 75, "offerable": True}]
    json.dump(board, open(P("board.json"), "w")); os.makedirs(P("board")); open(P("board", "neg_cache.tsv"), "w").write("L-meta-72 0\n")
    open(P("family-alerts.log"), "a").write("2026-11-30T12:00:00Z\tboard: 3\tOther family N\te.g. L-meta-70\n")
    tick(); assert load_state()["cur"]["id"] == "L-meta-71", load_state()["cur"]   # 70 refused, 72 in neg_cache
    st = load_state(); st["cur"] = None; save_state(st); open(P("busy-react"), "w").write("")
    board["gaps"].append({"id": "L-meta-90", "title": "Can one NOT gate shorten edge detection on 7?", "points": 90, "offerable": True})
    json.dump(board, open(P("board.json"), "w"))
    open(P("family-alerts.log"), "a").write("2026-12-01T12:10:00Z\tboard: 765\tCan one NOT gate shorten edge detection on N?\te.g. L-meta-90\n")
    os.environ["SKIP_FAMILIES"] = "One-a-side promise|Can one NOT gate shorten edge detection"
    tick(); assert load_state()["cur"] is None and "react-skip" in open(P("alerts.log")).read()   # skipped: no lease
    del os.environ["SKIP_FAMILIES"]
    assert "Can one NOT gate shorten edge detection" in skip_families()   # read from master/fleet/fleet.env
    shutil.rmtree(d); print("family_react demo ok")

if __name__ == "__main__":
    if "--demo" in sys.argv: demo()
    else:
        try: tick()
        except Exception as e: print("react tick failed: %r" % e, file=sys.stderr)

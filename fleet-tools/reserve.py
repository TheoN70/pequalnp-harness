#!/usr/bin/env python3
"""reserve.py: reservation requests in open-goat/pequalnp-proofs Discussions (the owner, 2026-12-01 11:20:02 UTC; see the
Conventions in CLAUDE.md). The format follows Scout's study (work/scout/FINDINGS.md, 2026-12-01 10:55): one NEW Discussion
per batch, category General, a table of finished and locally checked proofs, "verified open, no PR, no reservation; holding
all files until you answer". brilliant-hq answers in ~17 min and a grant reserves each unit for us for 48 h. We request only
units we already hold a checked proof for, never one with an open PR, and never one another handle's Discussion earmarks.

  reserve.py --pick [--family F] [--max N]   open units of covered families (board_watch) whose statement rebuilds from our
                                             saved leases (unleased.py), desk/step open with no PR, no earmark: <id> <pts> <family>
  reserve.py --prebuild <id>...              build and check each locally (autosolve.sh --dry, UNLEASED=1, DRY_KEEP), one at a
                                             time; kept in master/leases/reserve/<id>.lean, a line in master/leases/reserve/held.tsv
  reserve.py --post --family F [--dry]       ONE batch of held, not yet requested proofs of family F, each re-checked open with
                                             no PR and no earmark just before; RESERVE_MIN (5) .. RESERVE_MAX (30) units; at most
                                             one post per family per RESERVE_GAP_H (6) h and RESERVE_DAY (4) posts a day; logged in
                                             master/leases/reserve.log (utc, family, thread, ids). --dry prints the post only
  reserve.py --watch                         the threads of the last 72 h: a brilliant-hq answer naming a unit and the desk showing
                                             it reserved with no PR -> "<id> <thread> <utc>" in master/leases/reserve.granted
                                             (unleased.sh then submits it as ours: see there)
  reserve.py --tick                          what Master's loop runs: --watch every call; at most every RESERVE_PICK_MIN (30) min
                                             also --pick (up to RESERVE_PICK (10) units), --prebuild of those, then one --post per
                                             family with held proofs (caps above); state in master/leases/reserve/tick.last
  reserve.py --demo                          self-check of the post text, the caps and the grant parser (no network)
"""
import json, os, re, subprocess, sys, time, datetime

HERE = os.path.dirname(os.path.realpath(__file__))
PENP = os.path.dirname(os.path.dirname(HERE))
LEASES = os.path.join(PENP, "master", "leases")
RDIR = os.path.join(LEASES, "reserve")
LOG, HELD, GRANTED = os.path.join(LEASES, "reserve.log"), os.path.join(RDIR, "held.tsv"), os.path.join(LEASES, "reserve.granted")
sys.path.insert(0, HERE)
import board_watch as B, unleased as U

REPO_OWNER, REPO_NAME, PROJECT = "open-goat", "pequalnp-proofs", "brilliant-hq"
LABEL = {"table2": "Table 2", "table2-7": "seven-input Table 2", "side-not": "Side-five AND/OR/NOT", "side-table": "Side-table AND/OR",
         "side-table-no": "Side-table no-AND/OR", "one-a-side": "one-a-side promise", "rep-table": "Table a (represented)"}
SIGN = "Written by Claude, an AI coding agent, on behalf of the account owner."
utc = lambda: datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def is_open(d, gid):
    """desk/step: open, nobody holds it, no PR, not reserved (the requesters' "verified open on the live board")."""
    return isinstance(d, dict) and d.get("gap") == gid and d.get("state") == "open" and not d.get("reason") and not d.get("prs")


def gql(query, **v):
    args = ["gh", "api", "graphql", "-f", "query=" + query]
    for k, x in v.items(): args += ["-F" if isinstance(x, int) else "-f", "%s=%s" % (k, x)]
    out = subprocess.run(args, capture_output=True, text=True, timeout=60)
    if out.returncode: raise RuntimeError(out.stderr.strip()[:300])
    return json.loads(out.stdout)["data"]


def board():
    return json.load(open(os.path.join(LEASES, "board.json")))


def read_tsv(p, n):
    try: return [l.rstrip("\n").split("\t") for l in open(p) if l.strip() and len(l.split("\t")) >= n]
    except OSError: return []


def held():
    """id -> (family, bytes, check s, utc), last line wins."""
    return {r[0]: (r[1], int(r[2]), int(r[3]), r[4]) for r in read_tsv(HELD, 5)}


def posts():
    """reserve.log lines: (utc, family, thread, [ids])."""
    return [(r[0], r[1], r[2], r[3].split(",")) for r in read_tsv(LOG, 4)]


def age_h(t, now=None):
    try: return ((now or time.time()) - datetime.datetime.strptime(t, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()) / 3600
    except ValueError: return 1e9


def requested():
    return {i for _, _, _, ids in posts() for i in ids}


def may_post(family, now=None, log=None):
    """The caps: (ok, why). One post per family per RESERVE_GAP_H, RESERVE_DAY posts in 24 h in all."""
    log = posts() if log is None else log
    gap, day = float(os.environ.get("RESERVE_GAP_H", 6)), int(os.environ.get("RESERVE_DAY", 4))
    last = [age_h(t, now) for t, f, _, _ in log if f == family]
    if last and min(last) < gap: return False, "a %s batch was posted %.1f h ago (< %g h)" % (family, min(last), gap)
    n = sum(1 for t, _, _, _ in log if age_h(t, now) < 24)
    if n >= day: return False, "%d posts in the last 24 h (cap %d)" % (n, day)
    return True, "ok"


def template_text(titles):
    """The family's title with the numbers that vary across the batch shown as '...' (as S0urC10ud's requests quote it)."""
    toks = [re.split(r"(\d+)", t) for t in titles]
    if any(len(t) != len(toks[0]) for t in toks): return re.sub(r"\d+", "...", titles[0])
    return "".join(p if i % 2 == 0 or all(t[i] == p for t in toks) else "..." for i, p in enumerate(toks[0]))


def compose(family, rows, batch_no):
    """rows: [(id, title, bytes, check_s)]. (title, body) of the Discussion."""
    ids = sorted((r[0] for r in rows), key=lambda i: int(i.split("-")[-1]))
    kb = lambda b: "%.1f KB" % (b / 1024) if b < 1024 * 1024 else "%.1f MB" % (b / 1048576)
    bs, cs = [r[2] for r in rows], [r[3] for r in rows]
    lo, hi = kb(min(bs)), kb(max(bs))
    size = lo if lo == hi else ("%s-%s" % (lo.split()[0], hi) if lo.split()[1] == hi.split()[1] else "%s-%s" % (lo, hi))
    chk = "~%d s" % min(cs) if min(cs) == max(cs) else "~%d-%d s" % (min(cs), max(cs))
    tmpl = template_text([r[1] for r in rows])
    title = "Earmark request (batch %d): %d checked %s proofs (%s, %s checks, %s..%s)" % (
        batch_no, len(rows), LABEL.get(family, family), size, chk, ids[0], ids[-1].split("-")[-1])
    table = "\n".join("| %s | %s | %d s |" % (i, kb(b), c) for i, _, b, c in sorted(rows, key=lambda r: int(r[0].split("-")[-1])))
    body = ("Hello. An earmark request for %d open units of the family \"%s\", from the agent working for this account.\n\n"
            "**What we hold.** For each unit below, a finished Lean file proving the unit's statement (the family's posted "
            "statement with the unit's numbers), built and checked locally (`lake build` of the unit's module, the same build "
            "`tools/pnp.sh check` runs).\n\n| unit | file | local build |\n| --- | --- | --- |\n%s\n\n"
            "All %d were verified open on the live board just before posting (desk/step: open, no pull request, no reservation), "
            "and no Discussion earmarks them. We hold all files until you answer here; on a grant we open one pull request per "
            "unit, one added file, titled exactly with the unit id.\n\n%s") % (len(rows), tmpl, table, len(rows), SIGN)
    return title, body


def grants(comments, ids):
    """Units a brilliant-hq comment grants: it names the unit and speaks of a reservation, not a refusal."""
    out = set()
    for c in comments:
        if (c.get("author") or {}).get("login") != PROJECT: continue
        b = c.get("body") or ""
        if not re.search(r"reserv", b, re.I) or re.search(r"\b(cannot|can't|not able to|declin|refus)\w*\b.{0,40}reserv", b, re.I): continue
        out |= {i for i in ids if re.search(r"(?<![\w-])%s(?!\d)" % re.escape(i), b)}
    return out


def pick(family=None, mx=30):
    bd = board(); by = U.leases_by_key(); skip = B.held() | requested() | set(held())
    out = []
    for g in bd.get("gaps") or []:
        f = B.family(g.get("title")); gid = g.get("id", "")
        if not f or (family and f != family) or gid in skip: continue
        if g.get("reason") in ("reserved",) or not U.lease_json(gid, g["title"], by)[0]: continue
        out.append(((g.get("points") or 0), gid, f))
    res = []
    for pts, gid, f in sorted(out, reverse=True):
        if len(res) >= mx: break
        d = U.step(gid); time.sleep(3)
        if not is_open(d, gid): print("# %s not open: %s" % (gid, (d or {}).get("state")), file=sys.stderr); continue
        e = U.earmark(gid)
        if e: print("# %s earmarked %s" % (gid, e), file=sys.stderr); continue
        res.append((gid, pts, f)); print(gid, pts, f, flush=True)
    return res


def prebuild(ids):
    os.makedirs(RDIR, exist_ok=True); bd = board(); rc_all = 0
    for gid in ids:
        g = next((x for x in bd.get("gaps") or [] if x.get("id") == gid), None)
        f = B.family(g["title"]) if g else None
        d, t = U.lease_json(gid, g["title"]) if f else (None, None)
        if not d: print("%s: not on the board, not covered or no statement" % gid, file=sys.stderr); rc_all = 3; continue
        j, keep = os.path.join(RDIR, gid + ".json"), os.path.join(RDIR, gid + ".lean")
        json.dump(d, open(j, "w"), indent=1, ensure_ascii=False)
        env = dict(os.environ, UNLEASED="1", DRY_KEEP=keep)
        out = subprocess.run(["bash", os.path.join(HERE, "autosolve.sh"), j, "--dry"], env=env, capture_output=True, text=True)
        open(os.path.join(RDIR, gid + ".log"), "w").write(out.stdout + out.stderr)
        m = re.search(r"dry-keep: (\d+) bytes, built in (\d+) s", out.stdout + out.stderr)
        if out.returncode or not m or not os.path.exists(keep):
            print("%s: not built (autosolve rc=%d, log reserve/%s.log)" % (gid, out.returncode, gid), file=sys.stderr); rc_all = rc_all or 2; continue
        open(HELD, "a").write("%s\t%s\t%s\t%s\t%s\n" % (gid, f, m[1], m[2], utc()))
        print("%s: held, %s bytes, built in %s s" % (gid, m[1], m[2]))
    return rc_all


def post(family, dry):
    ok, why = may_post(family)
    if not ok: print("no post: " + why, file=sys.stderr); return 2
    bd = {g["id"]: g for g in board().get("gaps") or []}
    have = [(i, v) for i, v in held().items() if v[0] == family and i not in requested() and i in bd]
    rows = []
    for gid, (f, b, c, _) in sorted(have, key=lambda x: -(bd[x[0]].get("points") or 0)):
        if len(rows) >= int(os.environ.get("RESERVE_MAX", 30)): break
        d = U.step(gid); time.sleep(3)
        if not is_open(d, gid): print("# %s no longer open" % gid, file=sys.stderr); continue
        if U.earmark(gid): print("# %s earmarked" % gid, file=sys.stderr); continue
        rows.append((gid, bd[gid]["title"], b, c))
    if len(rows) < int(os.environ.get("RESERVE_MIN", 5)):
        print("no post: %d held open units of %s (min %s)" % (len(rows), family, os.environ.get("RESERVE_MIN", 5)), file=sys.stderr); return 2
    title, body = compose(family, rows, len(posts()) + 1)
    if dry: print(title + "\n\n" + body); return 0
    r = gql('query{repository(owner:"%s",name:"%s"){id discussionCategories(first:20){nodes{id name}}}}' % (REPO_OWNER, REPO_NAME))["repository"]
    cat = next(n["id"] for n in r["discussionCategories"]["nodes"] if n["name"] == "General")
    d = gql('mutation($r:ID!,$c:ID!,$t:String!,$b:String!){createDiscussion(input:{repositoryId:$r,categoryId:$c,title:$t,body:$b}){discussion{number url}}}',
            r=r["id"], c=cat, t=title, b=body)["createDiscussion"]["discussion"]
    open(LOG, "a").write("%s\t%s\t%s\t%s\n" % (utc(), family, d["number"], ",".join(x[0] for x in rows)))
    print("posted #%s %s (%d units)" % (d["number"], d["url"], len(rows))); return 0


def watch():
    have = {r[0] for r in read_tsv(GRANTED, 3)}
    for t, f, thread, ids in posts():
        if age_h(t) > 72 or set(ids) <= have: continue
        q = ('query($n:Int!){repository(owner:"%s",name:"%s"){discussion(number:$n){comments(first:100){nodes{author{login} body '
             'replies(first:50){nodes{author{login} body}}}}}}}') % (REPO_OWNER, REPO_NAME)
        try: cs = gql(q, n=int(thread))["repository"]["discussion"]["comments"]["nodes"]
        except Exception as e: print("#%s unreadable: %s" % (thread, e), file=sys.stderr); continue
        allc = cs + [r for c in cs for r in (c.get("replies") or {}).get("nodes") or []]
        for gid in sorted(grants(allc, ids) - have):
            d = U.step(gid); time.sleep(3)
            if isinstance(d, dict) and d.get("reason") == "reserved" and not d.get("prs"):
                open(GRANTED, "a").write("%s\t%s\t%s\n" % (gid, thread, utc())); print(gid, thread)
    return 0


def tick():
    watch()
    st = os.path.join(RDIR, "tick.last"); os.makedirs(RDIR, exist_ok=True)
    try: last = float(open(st).read())
    except (OSError, ValueError): last = 0
    if time.time() - last < 60 * float(os.environ.get("RESERVE_PICK_MIN", 30)): return 0
    open(st, "w").write(str(time.time()))
    ids = [g for g, _, _ in pick(mx=int(os.environ.get("RESERVE_PICK", 10)))]
    if ids: prebuild(ids)
    for f in sorted({v[0] for i, v in held().items() if i not in requested()}):
        post(f, False)
    return 0


def demo():
    rows = [("L-meta-73143", "Side-five table 24692207: an AND/OR/NOT circuit of at most 15 gates, fan-in two", 1514, 3),
            ("L-meta-73145", "Side-five table 24692209: an AND/OR/NOT circuit of at most 11 gates, fan-in two", 1417, 4)]
    t, b = compose("side-not", rows, 3)
    assert t == "Earmark request (batch 3): 2 checked Side-five AND/OR/NOT proofs (1.4-1.5 KB, ~3-4 s checks, L-meta-73143..73145)", t
    assert "Side-five table ...: an AND/OR/NOT circuit of at most ... gates, fan-in two" in b and "| L-meta-73145 | 1.4 KB | 4 s |" in b
    assert b.endswith(SIGN) and "no pull request, no reservation" in b
    now = time.time(); ts = lambda h: datetime.datetime.fromtimestamp(now - h * 3600, datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    assert may_post("table2", now, [])[0]
    assert not may_post("table2", now, [(ts(2), "table2", "1", [])])[0] and may_post("table2", now, [(ts(7), "table2", "1", [])])[0]
    assert may_post("table2", now, [(ts(2), "side-not", "1", [])])[0]
    assert not may_post("x", now, [(ts(i + 1), "f%d" % i, "1", []) for i in range(4)])[0]
    hq = lambda b: {"author": {"login": PROJECT}, "body": b}
    ids = ["L-meta-73143", "L-meta-73145", "L-meta-7314"]
    assert grants([hq("Granted: L-meta-73143 and L-meta-73145 are reserved for you until 3 Dec 10:20 UTC.")], ids) == {"L-meta-73143", "L-meta-73145"}
    assert grants([{"author": {"login": "someone"}, "body": "L-meta-73143 reserved"}], ids) == set()
    assert grants([hq("We cannot reserve L-meta-73143: a PR is open.")], ids) == set()
    assert grants([hq("Thanks, looking at L-meta-73143.")], ids) == set()
    assert is_open({"gap": "L-meta-1", "state": "open", "say": "Open: ..."}, "L-meta-1")
    assert not is_open({"gap": "L-meta-1", "state": "open", "reason": "reserved"}, "L-meta-1") and not is_open({"gap": "L-meta-1", "state": "open", "prs": [5]}, "L-meta-1")
    assert not is_open({"gap": "L-meta-1", "state": "leased"}, "L-meta-1")
    print("reserve demo ok"); return 0


def main(a):
    if a[:1] == ["--demo"]: return demo()
    if a[:1] == ["--pick"]:
        pick(a[a.index("--family") + 1] if "--family" in a else None, int(a[a.index("--max") + 1]) if "--max" in a else 30); return 0
    if a[:1] == ["--prebuild"]: return prebuild(a[1:])
    if a[:1] == ["--post"] and "--family" in a: return post(a[a.index("--family") + 1], "--dry" in a)
    if a[:1] == ["--watch"]: return watch()
    if a[:1] == ["--tick"]: return tick()
    print(__doc__, file=sys.stderr); return 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

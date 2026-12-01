#!/usr/bin/env python3
"""unleased.py: the narrow unleased path (owner's decision, 2026-12-01). A unit may be sent with `pnp.sh submit --unleased`
(10-point floor) only when ALL hold: it is `reserved` and the desk invites a finished proof for it (desk/step), it is in a
family we cover (a board_watch family and a size_dispatch route), and no lease is possible (grab.sh --unit refused).
Our own extra guards: no open PR on it (desk/step `prs`), no GitHub Discussion by another handle naming it (an earmark),
and its statement rebuilt from our saved leases of the same family, checked on other siblings first (the desk gives no
statement for a reserved unit; the data host other handles cite is not in join.txt, so it is never read).

  unleased.py --list [board.json] [--max N]   reserved covered units that pass every check now: `<id> <points> <family>`
                                               (one desk/step and one Discussion search per candidate, 3 s apart)
  unleased.py --confirm <id>                   exit 0 when desk/step still invites a finished proof, no PR, no earmark
  unleased.py --lease <id> <out.json> [board.json]   a lease-shaped JSON with an empty lease id for autosolve.sh
                                               (UNLEASED=1); exit 3 when no sibling template reproduces its family
  unleased.py --demo                           self-check on fixtures and on the saved leases
Exit 0 ok, 2 not invited / taken / earmarked, 3 not covered / no statement.
"""
import calendar, glob, json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(__file__))
PENP = os.path.dirname(os.path.dirname(HERE))
LEASES = os.path.join(PENP, "master", "leases")
sys.path.insert(0, HERE)
import board_watch as B

DESK = os.environ.get("DESK", "https://pequalnp.com/desk")
REPO, ME = "open-goat/pequalnp-proofs", "TheoN70"
NUM = re.compile(r"(?<![\d.])\d+(?!\d)")


def step(gid):
    """desk/step (read-only, allowed 2026-11-26) for one unit, or None."""
    try:   # curl, as every fleet tool: the site's firewall answers 403 (1010) to Python's default client
        out = subprocess.run(["curl", "-sSG", "--max-time", "15", DESK + "/step", "--data-urlencode", "gap=" + gid],
                             capture_output=True, text=True, timeout=30)
        d = json.loads(out.stdout)
        return d if isinstance(d, dict) else None
    except Exception:
        return None


def granted(now=None):
    """Units brilliant-hq reserved for us in the last 48 h (reserve.py --watch writes master/leases/reserve.granted)."""
    now = now or time.time(); out = set()
    try:
        for l in open(os.path.join(LEASES, "reserve.granted")):
            f = l.split()
            if len(f) >= 3 and now - calendar.timegm(time.strptime(f[2], "%Y-%m-%dT%H:%M:%SZ")) < 48 * 3600: out.add(f[0])
    except OSError: pass
    return out


def invited(d, gid, ours=None):
    """desk/step answer: open, reserved, the invitation to open a PR with a finished proof and no lease, no PR open.
    A unit granted to us (reserve.granted) needs only open + reserved + no PR: the desk's text for a holder may differ."""
    if not isinstance(d, dict) or d.get("gap") != gid: return False, "no answer"
    if d.get("state") != "open" or d.get("reason") != "reserved": return False, "state %s reason %s" % (d.get("state"), d.get("reason"))
    say = str(d.get("say") or "")
    if gid not in (granted() if ours is None else ours) and not ("finished proof" in say and "no lease" in say): return False, "no invitation in the desk's text"
    if d.get("prs"): return False, "PR open: %s" % d["prs"]
    return True, "invited"


def earmark(gid):
    """A Discussion by another handle that names this unit (an earmark request): its number, else None.
    Read-only GraphQL search; any failure counts as earmarked (no send on doubt)."""
    q = 'query($q:String!){search(query:$q,type:DISCUSSION,first:20){nodes{...on Discussion{number author{login} body title}}}}'
    try:
        out = subprocess.run(["gh", "api", "graphql", "-f", "query=" + q, "-f", "q=repo:%s %s" % (REPO, gid)],
                             capture_output=True, text=True, timeout=30)
        nodes = json.loads(out.stdout)["data"]["search"]["nodes"]
    except Exception:
        return "unknown (search failed)"
    pat = re.compile(r"(?<![\w-])%s(?!\d)" % re.escape(gid))
    for n in nodes:
        if (n.get("author") or {}).get("login") != ME and pat.search((n.get("title") or "") + " " + (n.get("body") or "")):
            return "#%s by %s" % (n.get("number"), (n.get("author") or {}).get("login"))
    return None


def text(g):
    """The unit's statement: `statement`, or a value unit's `template` (k is the hole @@VALUE@@)."""
    return g.get("statement") or g.get("template") or ""


def leases_by_key():
    """Saved lease answers (master/leases/L-*.json) grouped by board_watch's title key."""
    by = {}
    for f in glob.glob(os.path.join(LEASES, "L-*.json")):
        try: g = json.load(open(f))["gap"]
        except Exception: continue
        if isinstance(g, dict) and g.get("title") and text(g):
            by.setdefault(B.title_key(g["title"]), {})[g["id"]] = g
    return by


def rebuild(sib, title):
    """The statement of the unit titled `title`, from sibling gap `sib`: each title number that differs, replaced where it
    stands as a whole number in the sibling's statement. None when the titles do not align or a number maps two ways."""
    a, b = NUM.findall(sib["title"]), NUM.findall(title)
    if len(a) != len(b): return None
    m = {}
    for x, y in zip(a, b):
        if x != y:
            if m.get(x, y) != y: return None
            m[x] = y
    if any(y in m and m[y] != y for y in m.values()): return None   # a chain a->b, b->c: ambiguous in one pass
    return NUM.sub(lambda t: m.get(t.group(0), t.group(0)), text(sib))


def template(sibs, title):
    """A sibling whose rebuild reproduces EVERY other saved sibling exactly (at least 2; a family whose statements carry data
    not in the title, e.g. the candidate-family graphs, fails here), then the rebuilt statement; else None."""
    ids = sorted(sibs, key=lambda i: int(re.sub(r"\D", "", i) or 0), reverse=True)
    if any(re.search(r"0x[0-9a-fA-F]|\[[^\]]{200,}", text(g)) for g in sibs.values()):
        return None   # data literals in the statement (hex words, long lists): not a function of the title alone
    for t in ids[:12]:
        others = [o for o in ids if o != t]
        if len(others) >= 2 and all(rebuild(sibs[t], sibs[o]["title"]) == text(sibs[o]) for o in others):
            st = rebuild(sibs[t], title)
            if st: return t, st
    return None


def lease_json(gid, title, by=None):
    """A lease-shaped answer for autosolve.sh: gap rebuilt from a validated sibling, lease id empty. (dict, template id)."""
    by = by or leases_by_key()
    sibs = by.get(B.title_key(title))
    r = template(sibs, title) if sibs else None
    if not r: return None, None
    t, st = r
    n = gid.split("-")[-1]; pre = "_".join(gid.split("-")[:2])
    if sibs[t].get("kind") == "value":   # a value unit: no file until k is chosen (pnp.sh value writes V_<id>__k<k> from file_form)
        g = {"id": gid, "title": title, "template": st, "kind": "value", "imports": sibs[t].get("imports") or ["PEqualNP.Defs"],
             "file_form": "lean/PEqualNP/Outside/V_%s__k<k>.lean" % gid.replace("-", "_").replace("L_", "", 1)}
        for f in ("value_holes", "value_max_basis", "size_in_words"):
            if f in sibs[t]: g[f] = sibs[t][f]
        try:   # value_max is per unit: the board's, never a sibling's
            vm = next((x.get("value_max") for x in json.load(open(os.path.join(LEASES, "board.json"))).get("gaps") or [] if x.get("id") == gid), None)
            if vm is not None: g["value_max"] = vm
        except (OSError, ValueError): pass
        return {"gap": g, "lease": {"id": ""}, "unleased": True, "template": t}, t
    g = {"id": gid, "title": title, "statement": st, "file": "lean/PEqualNP/Outside/%s_%s.lean" % (pre, n),
         "module": "PEqualNP.Outside.%s_%s" % (pre, n), "imports": sibs[t].get("imports") or ["PEqualNP.Defs"]}
    if sibs[t].get("kind"): g["kind"] = sibs[t]["kind"]
    return {"gap": g, "lease": {"id": ""}, "unleased": True, "template": t}, t


def routed(path):
    """size_dispatch.py knows the statement's shape (exit 0)."""
    return subprocess.run([sys.executable, "-I", os.path.join(HERE, "size_dispatch.py"), path], capture_output=True).returncode == 0


def main(a):
    if a[:1] == ["--confirm"]:
        gid = a[1]; ok, why = invited(step(gid), gid)
        if not ok: print("%s: %s" % (gid, why), file=sys.stderr); return 2
        e = earmark(gid)
        if e: print("%s: earmarked by Discussion %s" % (gid, e), file=sys.stderr); return 2
        print("%s: invited, no PR, no earmark" % gid); return 0
    if a[:1] == ["--lease"]:
        gid, out = a[1], a[2]; board = json.load(open(a[3] if len(a) > 3 else os.path.join(LEASES, "board.json")))
        g = next((x for x in board.get("gaps") or [] if x.get("id") == gid), None)
        if not g or not B.family(g.get("title")): print("%s: not on the board or not a covered family" % gid, file=sys.stderr); return 3
        d, t = lease_json(gid, g["title"])
        if not d: print("%s: no saved sibling reproduces this family's statements" % gid, file=sys.stderr); return 3
        json.dump(d, open(out, "w"), indent=1, ensure_ascii=False)
        if not routed(out): os.remove(out); print("%s: size_dispatch does not route the rebuilt statement" % gid, file=sys.stderr); return 3
        print("%s: statement rebuilt from %s -> %s" % (gid, t, out)); return 0
    if a[:1] == ["--list"]:
        rest = [x for x in a[1:] if not x.startswith("--") and not x.isdigit()]
        board = json.load(open(rest[0] if rest else os.path.join(LEASES, "board.json")))
        mx = int(a[a.index("--max") + 1]) if "--max" in a else 10
        by = leases_by_key(); n = 0
        for pts, gid, tag in B.pick(board, B.held(), reserved=True):
            if n >= mx: break
            g = next(x for x in board["gaps"] if x["id"] == gid)
            if not lease_json(gid, g["title"], by)[0]: continue
            n += 1; ok, why = invited(step(gid), gid); time.sleep(3)
            if not ok: print("# %s %s" % (gid, why), file=sys.stderr); continue
            e = earmark(gid)
            if e: print("# %s earmarked %s" % (gid, e), file=sys.stderr); continue
            print(gid, pts, tag.split()[0])
        return 0
    if a[:1] == ["--demo"]: return demo()
    print(__doc__, file=sys.stderr); return 1


def demo():
    gid = "L-meta-7"
    ok_ans = {"gap": gid, "state": "open", "reason": "reserved", "prs": None, "say": "Reserved: the desk leases this step to nobody. "
              "Already hold a finished proof of it? Open your pull request by hand, with no lease: one added file"}
    assert invited(ok_ans, gid)[0]
    assert not invited({**ok_ans, "prs": [124334]}, gid)[0] and not invited({**ok_ans, "reason": "at_cap"}, gid)[0]
    global LEASES
    import tempfile; o = LEASES
    with tempfile.TemporaryDirectory() as LEASES:
        t = lambda h: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - h * 3600))
        open(os.path.join(LEASES, "reserve.granted"), "w").write("L-meta-1 9 %s\nL-meta-2 9 %s\n" % (t(1), t(50)))
        assert granted() == {"L-meta-1"}
    LEASES = o
    assert invited({**ok_ans, "say": "Reserved for TheoN70 until ..."}, gid, ours={gid})[0] and not invited({**ok_ans, "say": "x"}, gid, ours=set())[0]
    assert not invited({**ok_ans, "say": "leased"}, gid, ours=set())[0] and not invited({**ok_ans, "gap": "L-meta-8"}, gid)[0] and not invited(None, gid)[0]
    s1 = {"id": "L-meta-1", "title": "Side-five table 5377089: an AND/OR/NOT circuit of at most 8 gates, fan-in two",
          "statement": "∃ C, FanInTwo C ∧ ReadsBack 10 C ∧ C.size ≤ 8 ∧ Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5377089 (5 * i.val + j.val)) C"}
    s2 = {"id": "L-meta-2", "title": "Side-five table 9637954: an AND/OR/NOT circuit of at most 8 gates, fan-in two",
          "statement": "∃ C, FanInTwo C ∧ ReadsBack 10 C ∧ C.size ≤ 8 ∧ Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637954 (5 * i.val + j.val)) C"}
    s3 = {**s2, "id": "L-meta-3", "title": s2["title"].replace("8 gates", "11 gates"), "statement": s2["statement"].replace("≤ 8", "≤ 11")}
    assert rebuild(s1, s2["title"]) == s2["statement"] and rebuild(s1, s3["title"]) == s3["statement"]
    assert template({"L-meta-1": s1, "L-meta-2": s2, "L-meta-3": s3}, "Side-five table 24692207: an AND/OR/NOT circuit of at most 13 gates, fan-in two")[1] \
        == s1["statement"].replace("5377089", "24692207").replace("≤ 8", "≤ 13")
    # k = 5 would also rewrite "Fin 5" / "5 * i": a sibling that does not reproduce the others is never a template
    bad = {**s1, "title": s1["title"].replace("8 gates", "5 gates"), "statement": s1["statement"].replace("≤ 8", "≤ 5")}
    assert rebuild(bad, s2["title"]) != s2["statement"]
    assert template({"L-meta-9": bad}, s2["title"]) is None   # alone: nothing to check it against
    assert rebuild(s1, "Side-five table 1: an AND/OR/NOT circuit of at most 8 gates, fan-in two, 3 more") is None   # numbers do not align
    # on the saved leases: every family with >= 3 siblings, one sibling rebuilt from the others must be exact
    by = leases_by_key(); fams = ok = 0
    for k, sibs in by.items():
        if len(sibs) < 3: continue
        last = sorted(sibs)[0]; rest = {i: g for i, g in sibs.items() if i != last}
        r = template(rest, sibs[last]["title"])
        if r is None: continue
        fams += 1; ok += r[1] == text(sibs[last])
    assert fams and ok == fams, (ok, fams)
    print("unleased demo ok (%d saved families rebuilt exactly)" % fams); return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))

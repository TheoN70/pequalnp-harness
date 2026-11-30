#!/usr/bin/env python3
"""dek_fit.py: Table 2 at AND/OR size M = 14 (no AND/OR circuit of <= 13 gates; sol_gen.py's live says so and exits 3), on
Dekelsb's merged engine (L_meta_48533, open-goat/pequalnp-proofs#66269) through dek_gen.py regen, then one box compile.

usage: python3 -I dek_fit.py <lease.json> <out.lean>
  1. dek_gen.py regen on templates/t2m14_plain_48533.lean: instance, a 14-gate AND/OR witness (lst; none = exit 2, M >= 15),
     faces / kz, floor, grade raise lists, covers, cuts on heavy keys (one core, ~5-10 min, < 1 GB).
  2. rcompile.sh -m 16G (DEK_FIT_M) -t 30m on the box; the box must be up (box down: box_wait.sh asks box_auto for it before the regen,
     then waits up to 6 min after it; still down: exit 2, never a local test compile:
     Orchestrator 2026-11-30, a 12 min / 12 GB local compile belongs on the box). 0 errors = exit 0, the file is ready for
     autosolve's local check (12G, alone, polite: heavy_polite_acquire).
Measured 2026-11-30 (local capmem 12G, the same file): 48533 11:22 / 10.23 GB max RSS, 47447 9:58 / 11.68 GB, 0 errors.
DEK_FIT_NOBOX=1 (autosolve --dry tests only): no box compile, the dry run's local check is the test.
Exit 0 compiled, 2 no file (no witness, box down, compile failed), 3 not Table 2.
"""
import json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.realpath(__file__))
PENP = os.path.join(HERE, "..", "..")

def main():
    lease, out = sys.argv[1:3]
    gap = json.load(open(lease))["gap"]
    if not (gap.get("title") or "").startswith("Table 2:"): print("not a Table 2 unit", file=sys.stderr); sys.exit(3)
    boxf = os.path.join(PENP, "master", "leases", "box"); upf = os.path.join(PENP, "master", "leases", "box.up")
    import time
    nobox = os.environ.get("DEK_FIT_NOBOX") == "1"   # autosolve --dry tests only: regen alone, the dry run's local 12G check is the test
    down = lambda: not os.path.exists(boxf) or not os.path.exists(upf) or time.time() - os.path.getmtime(upf) > 180
    # box down (Orchestrator 2026-11-30: 49225, leased by desk/next with the box off, was released rc 2 in 2 min): box_wait.sh writes
    # master/leases/box.need now (box_auto.sh starts the box, ~2 min) and the regen below (~5-10 min) runs meanwhile
    bw = lambda w: subprocess.run([os.path.join(HERE, "box_wait.sh"), gap.get("id") or "?", "dek_fit", str(w)]).returncode
    if not nobox and down(): bw(0)
    tpl = os.path.join(HERE, "templates", "t2m14_plain_48533.lean")
    r = subprocess.run([sys.executable, "-I", os.path.join(HERE, "dek_gen.py"), "regen", tpl, lease, out], capture_output=True, text=True)
    sys.stderr.write(r.stderr[-3000:]); print(r.stdout.strip(), flush=True)
    if r.returncode: print("dek_fit: regen failed (rc=%d)" % r.returncode, file=sys.stderr); sys.exit(2)
    if nobox: print("wrote %s: M=14 (dek_gen regen, box compile skipped: DEK_FIT_NOBOX)" % out); return
    if down() and bw(os.environ.get("BOX_NEED_WAIT_S", "360")):   # still down after the regen: wait up to 6 min, then give up as before
        print("dek_fit: box down (box.up missing or > 3 min old): no M = 14 compile", file=sys.stderr); sys.exit(2)
    r = subprocess.run([os.path.join(HERE, "rcompile.sh"), "-m", os.environ.get("DEK_FIT_M", "16G"), "-p", "1", "-t", os.environ.get("DEK_FIT_T", "30m"),
                        os.path.abspath(out)], capture_output=True, text=True, env={**os.environ, "PNP_BOX": os.environ.get("PNP_BOX") or open(boxf).read().strip()})
    m = re.search(r" rc=(\d+) peak_kb=(\d*) errors=(\d+)", r.stdout)
    rl = out + ".rlog"
    log = open(rl, encoding="utf-8", errors="replace").read() if os.path.exists(rl) else ""
    if os.path.exists(rl): os.remove(rl)   # never left in the worktree next to the step file
    if not m: print("dek_fit: box compile gave no result (rc=%d): %s" % (r.returncode, (r.stdout + r.stderr)[-500:]), file=sys.stderr); sys.exit(2)
    rc, peak, errs = int(m.group(1)), m.group(2), int(m.group(3))
    print("dek_fit: box compile rc=%d errors=%d peak %s MB" % (rc, errs, int(peak) // 1024 if peak else "?"), flush=True)
    if rc or errs: print(log[-2000:], file=sys.stderr); sys.exit(2)
    print("wrote %s: M=14 (dek_gen regen, box-compiled)" % out)   # autosolve reads M= from this line (t2m: big local check)

if __name__ == "__main__":
    main()

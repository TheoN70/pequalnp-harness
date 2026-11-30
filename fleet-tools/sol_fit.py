#!/usr/bin/env python3
"""sol_fit.py: run sol_gen.py, compile, lower the restriction bounds the kernel rejects, repeat; then the final file.

usage: python3 -I sol_fit.py <lease.json> <out.lean> [--clone DIR] [--tries N] [--core C] [--value] [--gen sol_gen.py]
--value: a six-input value unit (sol_gen --value), its last stdout line "k=M module=..." passed through.
Each compile: `lake env lean` in <clone>/lean (default $PENP/pequalnp-proofs), under capmem -m $SOL_FIT_M (6G; value M = 12 > 6G) and master/heavy.lock,
pinned to one core (default: fleet-tools/slots 1 --range 8-13). Exit 0 when the final file compiles with no error.
"""
import json, os, re, subprocess, sys, time

HERE = os.path.dirname(os.path.realpath(__file__))
PENP = os.path.join(HERE, "..", "..")
arg = lambda k, d: sys.argv[sys.argv.index(k) + 1] if k in sys.argv else d
lease, out = sys.argv[1:3]
clone = arg("--clone", os.path.join(PENP, "pequalnp-proofs"))
tries = int(arg("--tries", "6"))

KMAX = [0]   # value: the k sol_gen reports. M = 12: roots in 8 parts peaked at 15.3 GB on 78405 after its rt fit (12G OOM on
# the box, 2026-11-29 20:47), 24 parts at 11.06 GB: k >= 12 regenerates with VALUE_ROOT_PARTS=24 (VALUE_M12_PARTS), fits get
# 16G on the box (its rt-lowering rounds peak higher than the final file), 12G locally, as the local check
def cap(remote=False): return os.environ.get("SOL_FIT_M") or (("16G" if remote else "12G") if KMAX[0] >= 12 else "6G")

WAITED = [False]
def compile_(path):
    # remote box when it answers (Orchestrator 2026-11-28: 86 Table 2 units, ~2 compiles each, ~3 h on the local heavy.lock)
    if not os.environ.get("LOCAL_ONLY"):
        up = os.path.join(PENP, "master", "leases", "box.up")
        if KMAX[0] >= 12 and not WAITED[0] and os.path.exists(os.path.join(PENP, "master", "leases", "box")) and \
                (not os.path.exists(up) or time.time() - os.path.getmtime(up) > 180):
            # M / k >= 12 (16G fit rounds; locally 12G alone under heavy.lock): ask box_auto for the box (box.need), wait <= 6 min once,
            # then the local fallback below as before (Orchestrator 2026-11-30: routes that need the box ask for it)
            WAITED[0] = True
            subprocess.run([os.path.join(HERE, "box_wait.sh"), json.load(open(lease))["gap"].get("id") or "?", "sol_fit"])
        r = subprocess.run([os.path.join(HERE, "rcompile.sh"), "-m", cap(True), "-p", "1", "-t", os.environ.get("SOL_FIT_T", "25m"), os.path.abspath(path)],
                           capture_output=True, text=True, env={**os.environ, "PNP_BOX": os.environ.get("PNP_BOX") or open(os.path.join(PENP, "master", "leases", "box")).read().strip()}) \
            if os.path.exists(os.path.join(PENP, "master", "leases", "box")) else None
        m = r and re.search(r" rc=(\d+)", r.stdout)
        if m:
            log = open(path + ".rlog", encoding="utf-8", errors="replace").read() if os.path.exists(path + ".rlog") else ""
            if os.path.exists(path + ".rlog"): os.remove(path + ".rlog")   # never left in the worktree next to the step file
            return int(m.group(1)), [int(x) for x in re.findall(r"^\S+?:(\d+):\d+: error", log, re.M)], log[-2000:]
    core = arg("--core", None) or subprocess.run([os.path.join(HERE, "slots"), "1", "--range", "8-13"],
                                                 capture_output=True, text=True).stdout.strip() or "13"
    r = subprocess.run(["flock", os.path.join(PENP, "master", "heavy.lock"), "taskset", "-c", core,
                        os.path.join(HERE, "capmem"), "-m", cap(), "-t", os.environ.get("SOL_FIT_T", "25m"), "lake", "env", "lean", os.path.abspath(path)],
                       cwd=os.path.join(clone, "lean"), capture_output=True, text=True)
    errs = [int(m) for m in re.findall(r"^\S+?:(\d+):\d+: error", r.stdout + r.stderr, re.M)]
    return r.returncode, errs, (r.stdout + r.stderr)[-2000:]

def gen(extra):
    cmd = [sys.executable, "-I", os.path.join(HERE, arg("--gen", "sol_gen.py")), lease, out, "--clone", clone] + extra + (["--value"] if "--value" in sys.argv else [])
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode: print(r.stderr or r.stdout, file=sys.stderr); sys.exit(r.returncode)
    m = re.search(r"^k=(\d+) ", r.stdout, re.M)
    if m: KMAX[0] = int(m.group(1))
    m = re.search(r"^wrote .* M=(\d+),", r.stdout, re.M)   # Table 2: M >= 12 needs ~10 GB (Harness4 2026-11-29: 84713's diag
    if m and "--value" not in sys.argv: KMAX[0] = max(KMAX[0], int(m.group(1)))   # file 10.2 GB on the box; 3 fits OOM at 6G)
    if KMAX[0] >= 12 and "--value" in sys.argv and "VALUE_ROOT_PARTS" not in os.environ:   # M = 12 value file: regenerate with finer root parts
        os.environ["VALUE_ROOT_PARTS"] = os.environ.get("VALUE_M12_PARTS", "24")
        return gen(extra)
    print(r.stdout.strip(), flush=True)

fix = {}
for k in range(tries):
    rtarg = ["--rt", ",".join("%d:%d" % kv for kv in fix.items())] if fix else []
    gen(rtarg + ["--diag"])
    lines = open(out, encoding="utf-8").read().split("\n")
    rc, errs, tail = compile_(out)
    bad = [re.search(r"-- RT (\d+) (\d+)$", lines[e - 1]) for e in errs if "-- RT " in lines[e - 1]]
    print("try %d: rc=%d, %d errors, %d rt entries rejected: %s" % (k, rc, len(errs), len(bad), [b.groups() for b in bad]), flush=True)
    if not bad: break
    for b in bad: fix[int(b.group(1))] = max(0, int(b.group(2)) - 1)
rtarg = ["--rt", ",".join("%d:%d" % kv for kv in fix.items())] if fix else []
gen(rtarg)
if not (rc == 0 and not errs):   # the diag file compiled clean: the final one is it minus the per-entry checks
    rc, errs, tail = compile_(out)
print("final: rc=%d errors at lines %s" % (rc, errs), flush=True)
if rc or errs: print(tail); sys.exit(1)
print("OK", out, "rt fixes", fix)

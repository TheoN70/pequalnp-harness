#!/usr/bin/env bash
# Compile .lean files on the remote compile box, in parallel, each under its own memory cap; logs come back here.
#   PNP_BOX=root@<host> rcompile.sh [-m 12G] [-p 20] [-t 40m] <file.lean>...
# Box set up by Harness2 (2026-11-28): elan + the proofs clone at /root/pequalnp-proofs (read-only, no push creds),
# Mathlib cache fetched. Prints "<file> rc=<rc> peak_kb=<kb> errors=<n>" per file; full log next to it as <file>.rlog.
# A remote result is only a measurement: re-check locally with tools/pnp.sh check before any submit. The box holds
# no GitHub token and no desk access; its address stays in PNP_BOX (never in this public repo).
# rc 0 = compiles, 137 = over the cap, 124 = past -t. Nothing is submitted from the box: check + submit stay here.
set -u
box=${PNP_BOX:-$(cat "$(dirname "$(readlink -f "$0")")/../master/leases/box" 2>/dev/null)}; [ -n "$box" ] || exit 76; [ -e "$(dirname "$(readlink -f "$0")")/../master/leases/box.owner-hold" ] && exit 76; mem=12G;   # the owner holds the box stopped (2026-12-02): local at once
mem=12G; par=20; tmo=40m
# --warm (box_auto, at most every BOX_WARM_MIN = 3 min while the box runs; Orchestrator 2026-11-30): fetch upstream into the box
# clone, and when origin/main moved check it out and rebuild PEqualNP.Defs, under /root/rcompile.lock. A first fetch after
# ~40 idle min of merges took 72 s (00:32 UTC) under that lock, with every unit's first compile queued behind it; a warm
# clone fetches in ~1 s. Logs "warm" lines (box-warm.log), never "rcompile" ones, so box_auto's idle clock is untouched.
if [ "${1:-}" = --warm ]; then
  SO="-o BatchMode=yes -o ConnectTimeout=5 -o ServerAliveInterval=30 -o ServerAliveCountMax=6"; t0=$(date +%s)
  out=$(timeout "${BOX_WARM_S:-900}" ssh $SO "$box" "cd /root/pequalnp-proofs && . /root/.elan/env && flock -w 600 /root/rcompile.lock sh -c 'o=\$(git rev-parse HEAD); timeout 300 git fetch -q origin && n=\$(git rev-parse origin/main) && if [ \"\$o\" = \"\$n\" ]; then echo same; else git checkout -q -f --detach origin/main && cd lean && { find .lake/build/lake.lock -mmin +15 -delete 2>/dev/null; timeout 900 lake build -q PEqualNP.Defs >/dev/null; } && echo moved; fi'" 2>&1); rc=$?
  echo "$(date -u +%FT%TZ) warm rc=$rc secs=$(( $(date +%s) - t0 )) $(echo "$out" | tail -1)"; exit $rc
fi
while getopts m:p:t: o; do case $o in m) mem=$OPTARG;; p) par=$OPTARG;; t) tmo=$OPTARG;; *) exit 2;; esac; done; shift $((OPTIND - 1))
[ $# -gt 0 ] || { echo "usage: rcompile.sh [-m 12G] [-p 20] [-t 40m] <file.lean>..." >&2; exit 2; }
SO="-o BatchMode=yes -o ConnectTimeout=5 -o ServerAliveInterval=30 -o ServerAliveCountMax=6"; down=$(dirname "$(readlink -f "$0")")/../master/leases/box.down
[ -n "$(find "$down" -mmin -5 2>/dev/null)" ] && exit 76   # box seen down < 5 min ago
# every setup call is time-bounded (Orchestrator 2026-11-29: a stalled rcompile held 2 rc 8 slots 27 min): unreachable = exit 76 in <= RCOMPILE_PROBE_S (30)
fr=$(timeout "${RCOMPILE_PROBE_S:-30}" ssh $SO "$box" "df -BG --output=avail / | tail -1 | tr -dc 0-9" 2>/dev/null) || { touch "$down"; exit 76; }
[ "${fr:-0}" -ge "${BOX_DISK_MIN_G:-10}" ] || { echo "$(date -u +%FT%TZ) rcompile refused: box has ${fr}G free" >> "$(dirname "$down")/box-disk-low.log"; exit 76; }   # caller compiles locally
t0=$(date +%s); job=j$$-$t0; timeout 30 ssh $SO "$box" "mkdir -p /root/jobs/$job" || exit 76
timeout 300 scp -q $SO "$@" "$box:/root/jobs/$job/" || exit 76
ssh $SO "$box" "systemctl set-property --runtime pnpbox.slice MemoryMax=${BOX_MAX:-115G} 2>/dev/null; cd /root/pequalnp-proofs && . /root/.elan/env && flock -w 600 /root/rcompile.lock sh -c 'timeout 120 git fetch -q origin && git checkout -q -f --detach origin/main && cd lean &&
    find .lake/build/lake.lock -mmin +15 -delete 2>/dev/null; timeout 900 lake build -q PEqualNP.Defs >/dev/null' || exit 1
  cd lean
  ls /root/jobs/$job/*.lean | xargs -P $par -I{} sh -c 'systemd-run --scope --slice=pnpbox.slice -q -p MemoryMax=$mem -p MemorySwapMax=0 timeout $tmo /usr/bin/time -v lake env lean {} > {}.rlog 2>&1; echo \"\$(basename {}) rc=\$? peak_kb=\$(grep -oP \"Maximum resident set size \\(kbytes\\): \\K\\d+\" {}.rlog) errors=\$(grep -c \": error\" {}.rlog)\"'"
for f in "$@"; do timeout 120 scp -q $SO "$box:/root/jobs/$job/$(basename "$f").rlog" "$f.rlog"; done
timeout 60 ssh $SO "$box" "rm -r /root/jobs/$job"
# remote use log for the owner's cost call (remote seconds vs PRs): master/leases/remote-hours.log
echo "$(date -u +%FT%TZ) rcompile${RRUN_BG:+-bg} files=$# secs=$(( $(date +%s) - t0 )) $*" >> "$(dirname "$(readlink -f "$0")")/../master/leases/remote-hours.log"

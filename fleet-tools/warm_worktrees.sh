#!/usr/bin/env bash
# warm_worktrees.sh [first] [last]: build the helper modules every route's file imports in each FREE autosolve worktree, so the first unit that lands there
# does not rebuild them in its check (Harness2 2026-12-03: first use of a family in a worktree cost 10-28 s of dependency builds, the unit itself 4-6 s).
# One worktree at a time (flock -n on its lock: a busy one is skipped), capmem 6G, nice. WARM_MODS overrides the module list.
T=$(dirname "$(readlink -f "$0")"); P=$(dirname "$(dirname "$T")")
MODS=${WARM_MODS:-"PEqualNP.Library.Helpers.ReplayCol PEqualNP.MetaComplexity.Helpers.Shannon PEqualNP.MetaComplexity.Helpers.Support PEqualNP.MetaComplexity.Helpers.OrChain PEqualNP.MetaComplexity.Helpers.Columns PEqualNP.MetaComplexity.Helpers.Parity PEqualNP.MetaComplexity.Helpers.PermInputs"}
for i in $(seq "${1:-1}" "${2:-20}"); do
  wt=$P/pequalnp-auto$i; [ -d "$wt/lean" ] || continue
  exec 7>"$wt.lock"; flock -n 7 || { echo "auto$i busy: skipped"; continue; }
  t0=$SECONDS; git -C "$wt" checkout -q -f --detach upstream/main || continue
  (cd "$wt/lean" && nice "$T/capmem" -m 6G -t 15m lake build $MODS >/dev/null 2>&1); echo "auto$i rc=$? $((SECONDS-t0)) s"
  exec 7>&-
done

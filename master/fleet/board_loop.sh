#!/bin/bash
# ponytail: one desk/board read per minute (owner rule). Covered families only (board_filter.py: two-lit, signed k>=12).
# Normal: up to MAX leases/min onto free auto slots. Burst (>= 5 offerable, Orchestrator 20:33): every free auto slot + free normal lane.
# Always stops 3 below capacity.
MAX=${MAX:-3}
export PATH=$HOME/.local/bin:$PATH   # scw for box_auto.sh
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"; S=$P/master/leases/board
. "$D/fleet.env"   # SKIP_FAMILIES, lanes, SLOTS_RANGE, PNP_MODEL, SKIP_CATS
. "$D/wake_wait.sh"   # Harness2 2026-12-03: wake the idle wait on an offerable_now jump (stats polls), never before the 61 s board floor
while true; do
  LR=$(date +%s)   # epoch of this board read: wake_wait never returns before LR + 61
  bc=$(curl -s --compressed --max-time 60 -o master/leases/board.json.tmp -w '%{http_code}' https://pequalnp.com/desk/board 2>/dev/null)   # the code: a 429 ends the fast floor
  if [ "$bc" = 200 ] && [ -s master/leases/board.json.tmp ]; then mv master/leases/board.json.tmp master/leases/board.json; elif [ "$bc" = 429 ]; then board_429 "$LR"; fi
  [ "${REACT:-1}" = 0 ] || ! due react || python3 -I fleet-tools/family_react.py >> $S/react.out 2>&1   # owner order 2 (Harness4 cbd4fdc): new family-alerts line -> one sample in slot react
  [ "${UNL:-1}" = 0 ] || { now=$(date +%s); last=$(cat $S/unl.last 2>/dev/null || echo 0); [ $((now-last)) -ge 600 ] && { echo $now > $S/unl.last; ( flock -n 9 || exit 0; bash fleet-tools/unleased.sh --next >> $S/unleased.out 2>&1 ) 9>$S/unl.lock 8>&- & }; }   # owner 2026-12-01, Harness2 b1d88d1: narrow unleased path, every 10 min, never in parallel
  [ "${RESERVE:-1}" = 0 ] || { now=$(date +%s); last=$(cat $S/reserve.last 2>/dev/null || echo 0); [ $((now-last)) -ge 300 ] && { echo $now > $S/reserve.last; ( flock -n 9 || exit 0; python3 -I fleet-tools/reserve.py --tick >> $S/reserve.out 2>&1 ) 9>$S/reserve.lock 8>&- & }; }   # owner OK in Master chat 2026-12-01: reservation requests in Discussions (Harness2 reserve.py), every 5 min, never in parallel
  python3 -I fleet-tools/board_watch.py --max 3000 < master/leases/board.json 2>/dev/null | python3 -I $D/board_filter.py master/leases/board.json all > $S/board.all; python3 -I $D/board_filter.py master/leases/board.json trickle < $S/board.all > $S/board.cand
  h0=$(wc -l < $S/board.hist 2>/dev/null || echo 0)
  awk -v t="$(date -u +%FT%TZ)" 'FILENAME==ARGV[1]{p[$1]=1;next} !($1 in p){print t, $1, $3, $2}' $S/board.prev $S/board.all >> $S/board.hist 2>/dev/null; cp $S/board.all $S/board.prev   # Scout: newly offerable ids per minute (Orchestrator 2026-11-29)
  wave_mode $(( $(wc -l < $S/board.hist 2>/dev/null || echo 0) - h0 )) "$(date +%s)"   # WAVE-FAST: 20 s board floor while a new covered unit was seen < WAVE_WIN_S ago (owner 2026-12-03)
  n=$(wc -l < $S/board.all); slots="auto1 auto2 auto3 auto4 auto5 auto6 auto7"; lim=$MAX
  [ -n "$(find master/leases/box.up -mmin -2 2>/dev/null)" ] && slots="$slots auto8 auto9 auto10 auto11 auto12 auto13 auto14 auto15 auto16 auto17 auto18 auto19 auto20"   # box answers (grab.sh box_up marker)
  if [ "$n" -ge 5 ]; then [ -e master/leases/lanes.closed ] || slots="$slots $NORMAL_LANES"; lim=${BURST_LIM:-8}; cp $S/board.all $S/board.cand; echo "BURST $(date -u +%T) $n offerable $(cut -d" " -f3 $S/board.all | sort | uniq -c | tr -s " " | tr "\n" ",")"; fi
  [ "$WF" = 1 ] && lim=$(( (lim * BF + 60) / 61 ))   # the per-minute lease rate stays: a pass every BF s gets its share
  for f in famcold warmmax newprobe; do [ -s $S/$f.tsv ] && sed -i '/^value6pre /d' $S/$f.tsv; done; rm -f $S/probe-value6pre $S/probe-new-value6pre   # value6pre (kept pre-built file) is never cold, never probe-limited (Orchestrator 2026-12-02)
  touch $S/warmmax.tsv; awk -v now="$(date +%s)" 'FILENAME==ARGV[1]{if($2>now) c[$1]=1; next} FILENAME==ARGV[2]{if($2==0||$2>now) n[$1]=1; next} FILENAME==ARGV[3]{w[$1]=$2; next} {i=$1; sub(/.*-/,"",i)} !($3 in c) && !($1 in n) && !(($3 in w) && i+0<=w[$3])' $S/famcold.tsv $S/neg_cache.tsv $S/warmmax.tsv $S/board.all > $S/board.box 2>/dev/null
  [ -e $S/deskhold.until ] && [ "$(date +%s)" -lt "$(cat $S/deskhold.until)" ] && : > $S/board.box   # desk hands out nothing: no box start for it
  ! due boxauto || BOX_BOARD=$S/board.box bash fleet-tools/box_auto.sh >> $S/box_auto.out 2>&1   # owner OK 2026-11-28 ~21:00: start/stop the remote box from board.cand (no-op without master/leases/box.scw)
  cap=$(cat master/leases/capacity 2>/dev/null || echo 12); k=0; t0=$(date +%s)
  # desk rations leases while its check queue is long (Orchestrator 2026-11-29 ~15:00): after a "check queue" refusal,
  # no attempt for 10 min, then ONE probe (highest points); the burst resumes only after a lease succeeds.
  [ -e $S/pause.until ] && [ "$(date +%s)" -lt "$(cat $S/pause.until)" ] && { sleep 60; continue; }
  Q=$S/queue.until; if [ -e $Q ]; then [ "$(date +%s)" -lt "$(cat $Q)" ] && { sleep 60; continue; }; lim=1; fi
  python3 -I $D/rr_sort.py $S/board.cand $S/famcold.tsv   # round robin across families, cold ones skipped (Orchestrator 16:2x)
  # pass.list: this pass's order. After a "held" / PR-open refusal the next ~5 ids of the same run (same family, id within +12) go to
  # the end of the list (Orchestrator 2026-12-01: others lease in order, the held ones cluster right after a refusal); appended
  # lines carry "D" and are tried normally then; nothing is dropped, the next pass sees them again.
  cp $S/board.cand $S/pass.list; : > $S/pass.defer; pb=0; coldp=""
  while read -r id pts fam _key; do
    [ "$k" -lt "$lim" ] || break
    case " $coldp " in *" $fam "*) continue;; esac
    # probe-2 (Orchestrator 2026-12-01): a family in warmmax.tsv (warmed by timeout or new-id after going cold) gets at most 2 tries
    # on its old ids (<= the max when it went cold); both taken -> cold again 60 min; one free -> family fully warm (warmmax entry dropped).
    wmx=$(awk -v f="$fam" '$1==f{print $2}' $S/warmmax.tsv 2>/dev/null); old=0
    if [ -n "$wmx" ] && [ "${id##*-}" -le "$wmx" ]; then old=1; PF=$S/probe-$fam; pm=; read -r pm pt pk 2>/dev/null < $PF; [ "$pm" = "$wmx" ] || { pt=0; pk=0; }
      [ "$pt" -lt 2 ] || continue; fi
    # new-id probe (Orchestrator 2026-12-01): after a new-id warm a family tries at most 2 ids above its cold-time max; both taken ->
    # cold again at once; one free -> fully warm (entry dropped).
    npx=$(awk -v f="$fam" '$1==f{print $2}' $S/newprobe.tsv 2>/dev/null); nw=0
    if [ -n "$npx" ] && [ "${id##*-}" -gt "$npx" ]; then nw=1; NPF=$S/probe-new-$fam; pm=; read -r pm pt pk 2>/dev/null < $NPF; [ "$pm" = "$npx" ] || { pt=0; pk=0; }
      [ "$pt" -lt 2 ] || continue; fi   # family went cold earlier in this pass: no more tries on it (Orchestrator 2026-12-01: 3 Table 2 tries after its FAMILY-COLD at 18:13)
    if [ "$_key" != D ] && grep -qx "$id" $S/pass.defer; then echo "$id $pts $fam D" >> $S/pass.list; pb=$((pb+1)); continue; fi
    held=$(grep -l . master/leases/busy-* 2>/dev/null | wc -l); [ "$held" -lt $((cap-3)) ] || break
    if [ "$fam" = table2 ]; then   # cap: at most 2 Table 2 held at once (68 leased since 20:40, 0 PRs, box load 37; Orchestrator 21:27)
      t2=0; for f in master/leases/busy-*; do i=$(cat "$f" 2>/dev/null); [ -n "$i" ] && grep -q '"title": "Table 2:' "master/leases/$i.json" 2>/dev/null && t2=$((t2+1)); done
      [ "$t2" -lt "$(cat $S/table2.cap 2>/dev/null || echo 2)" ] || continue   # cap from board/table2.cap (Orchestrator 2026-11-29 22:4x)
    fi
    slot=""; for s in $slots; do [ -s master/leases/busy-$s ] || { slot=$s; break; }; done
    [ -n "$slot" ] || break
    # Orchestrator 2026-11-30 ~10:4x: skip units known to be taken (neg_cache.tsv: "<id> <until epoch, 0 = for good>"),
    # and while >= 3 of the last 10 by-name tries hit "another handle's PR", precheck desk/step (1 call, counted in the budget)
    now=$(date +%s); NC=$S/neg_cache.tsv; RC=$S/recent.txt
    u=$(awk -v i="$id" '$1==i{print $2}' $NC 2>/dev/null | tail -1)
    if [ -n "$u" ] && { [ "$u" = 0 ] || [ "$now" -lt "$u" ]; }; then echo "SKIP-NEG $(date -u +%T) $id $fam"; continue; fi
    if [ "${PRECHECK:-0}" = 1 ] && [ "$(tail -10 $RC 2>/dev/null | grep -c '^pr$')" -ge 3 ]; then   # off by default (Orchestrator 15:2x: desk/step said open for all 16 PR-open units)
      st=$(curl -sG --max-time 20 https://pequalnp.com/desk/step --data-urlencode gap="$id" </dev/null | python3 -I -c 'import json,sys
try: print(json.load(sys.stdin).get("state",""))
except Exception: print("")'); k=$((k+1))
      case "$st" in pr_open) echo "$id 0" >> $NC; echo "SKIP-PR $(date -u +%T) $id $fam pr_open"; continue;;
                    leased) echo "$id $((now+1800))" >> $NC; echo "SKIP-PR $(date -u +%T) $id $fam leased"; continue;; esac
      [ "$k" -lt "$lim" ] || break
    fi
    r=$(bash master/grab.sh --unit "$id" "$slot" 2>&1 | tail -1)
    case "$r" in   # desk-wide refusals: pause every by-name try, never per id (Orchestrator 2026-11-30 ~14:3x)
      *"could not answer"*) echo $(( $(date +%s) + 60 )) > $S/pause.until; echo "PAUSE-NOANSWER $(date -u +%T) 1 min"; break;;
      *"Handing out new steps is paused"*) echo $(( $(date +%s) + 300 )) > $S/pause.until; echo $(( $(date +%s) + 420 )) > $S/deskhold.until;    echo "PAUSE-DESKHOLD $(date -u +%T) desk paused new steps: 5 min"; break;;
      *"loading its list"*) echo $(( $(date +%s) + 120 )) > $S/pause.until; echo "PAUSE-LOADING $(date -u +%T) 2 min"; break;;
    esac
    echo "BOARD $(date -u +%T) $id $pts $fam -> $slot: $r"; k=$((k+1))
    case "$r" in *"list of open pull requests"*) echo $(( $(date +%s) + 120 )) > $S/pause.until; echo "PAUSE-PRLIST $(date -u +%T) desk PR list stale: whole pass paused 2 min"; break;; esac   # desk-wide, never per id (Orchestrator 10:5x)
    FR=$S/fam-$fam.recent; case "$r" in *"another handle's PR"*|*"(held)"*) echo pr >> $FR;; leased*) echo ok >> $FR;; esac   # held by another counts as taken (Orchestrator 18:3x)
    if [ "$(tail -10 $FR 2>/dev/null | grep -c '^pr$')" -ge 8 ]; then mx=$(awk -v f="$fam" '$3==f{sub(/.*-/,"",$1); if($1+0>m) m=$1+0} END{print m+0}' $S/board.all); echo "$fam $(( $(date +%s) + 3600 )) $mx" >> $S/famcold.tsv; : > $FR; coldp="$coldp $fam"; echo "FAMILY-COLD $(date -u +%T) $fam: 8 of its last 10 tries had another handle's PR, cold until a new id or 60 min"; fi
    case "$r" in *"another handle's PR"*) echo "$id 0" >> $NC; echo pr >> $RC;;
                 *"(held)"*|*resting_after_submit*|*"already looked"*) echo "$id $((now+1800))" >> $NC;;
                 leased*) echo ok >> $RC;; esac   # only lease outcomes (leased / another handle's PR) feed the precheck window
    if [ "$old" = 1 ]; then pt=$((pt+1)); case "$r" in *"another handle's PR"*|*"(held)"*) pk=$((pk+1));; esac; echo "$wmx $pt $pk" > $PF
      if [ "$pt" -ge 2 ] || [ "$pk" -lt "$pt" ]; then echo "FAMILY-PROBE $(date -u +%T) $fam $pk taken/$pt"
        if [ "$pk" -ge 2 ]; then echo "$fam $(( $(date +%s) + 3600 )) $wmx" >> $S/famcold.tsv; coldp="$coldp $fam"; echo "FAMILY-COLD $(date -u +%T) $fam: probe 2/2 taken, cold 60 min"
        else awk -v f="$fam" '$1!=f' $S/warmmax.tsv > $S/warmmax.tmp && mv $S/warmmax.tmp $S/warmmax.tsv; fi; rm -f $PF; fi; fi
    if [ "$nw" = 1 ]; then pt=$((pt+1)); case "$r" in *"another handle's PR"*|*"(held)"*) pk=$((pk+1));; esac; echo "$npx $pt $pk" > $NPF
      if [ "$pt" -ge 2 ] || [ "$pk" -lt "$pt" ]; then echo "FAMILY-PROBE $(date -u +%T) $fam $pk taken/$pt new-id"
        if [ "$pk" -ge 2 ]; then cmx=$(awk -v f="$fam" '$3==f{sub(/.*-/,"",$1); if($1+0>m) m=$1+0} END{print m+0}' $S/board.all); echo "$fam $(( $(date +%s) + 3600 )) $cmx" >> $S/famcold.tsv; coldp="$coldp $fam"; echo "FAMILY-COLD $(date -u +%T) $fam: new-id probe 2/2 taken, cold until a newer id or 60 min"; fi
        awk -v f="$fam" '$1!=f' $S/newprobe.tsv > $S/newprobe.tmp && mv $S/newprobe.tmp $S/newprobe.tsv; rm -f $NPF; fi; fi
    case "$r" in *"another handle's PR"*|*"(held)"*) n0=${id##*-}; awk -v f="$fam" -v n="$n0" -v p="${id%-*}-" '$3==f && index($1,p)==1 {m=substr($1,length(p)+1)+0; if (m>n && m<=n+12) print m, $1}' $S/board.cand | sort -n | head -5 | cut -d" " -f2 >> $S/pass.defer;; esac
    case "$r" in leased*) rm -f $Q;; *"check queue"*) echo $(( $(date +%s) + 300 )) > $Q; echo "PAUSE-QUEUE $(date -u +%T) $id: check-queue cap, no lease attempt for 5 min"; break;; esac
    case "$r" in *429*|*[Rr]ate*[Ll]imit*|*[Tt]oo*[Mm]any*) echo "BACKOFF $(date -u +%T) 429, 60 s"; sleep 60; break;; esac   # Orchestrator 21:06
  done < $S/pass.list
  [ "$pb" -gt 0 ] && echo "PUSHBACK $(date -u +%T) $pb ids moved to the end of the pass"
  # a burst pass that used its whole try budget starts again as the desk minute turns, not 60 s after it ended (Orchestrator 2026-12-01: hull batch 2, median 153 s board -> LEASED)
  if [ "$WF" = 1 ]; then fast_wait "$LR"; elif [ "${k:-0}" -ge "$lim" ] && [ "$lim" -gt 1 ]; then now=$(date +%s); w=$(( 61 - now % 60 )); [ $(( t0 + 61 - now )) -gt $w ] && w=$(( t0 + 61 - now )); sleep $w; else wake_wait "${IDLE_S:-60}" "$LR"; fi
done

#!/bin/bash
# Harness4 2026-11-30 (c8248f0): sort board_watch's "big" Table 2 tables into 14 / 15+ in table2_m.tsv, every ~10 min.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/table2_m14.lock python3 -I fleet-tools/table2_m14.py --max 10 >> master/leases/table2_m14.out 2>&1
  sleep 600
done

#!/bin/bash
# Harness4 243616e (Master loop 2026-12-01): keep sixval_k.tsv filled for board_watch (6x6 AND/OR value titles, measured k <= 14).
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/sixval_cache.lock python3 -I fleet-tools/sixval_cache.py --max 24 -j 12 >> master/leases/sixval_cache.out 2>&1
  sleep 600
done

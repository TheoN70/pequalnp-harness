#!/bin/bash
# Harness2 2026-11-30 (3b7aef5): keep value7_k.tsv filled for board_watch.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/value7_cache.lock python3 -I fleet-tools/value7_cache.py --max 48 >> master/leases/value7_cache.out 2>&1
  sleep 120
done

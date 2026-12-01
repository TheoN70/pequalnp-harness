#!/bin/bash
# Harness2 2026-11-29 (3d0fe74): keep master/leases/value6_k.tsv up to date for board_watch, every ~5 min.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/value6_cache.lock python3 -I fleet-tools/value6_cache.py -j 2 --max 40 >> master/leases/value6_cache.out 2>&1
  sleep 300
done

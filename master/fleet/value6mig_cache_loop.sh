#!/bin/bash
# Harness4 dfb3a9c (Orchestrator milestone 3; Master loop 2026-12-02): pre-build k = 13 value6 files on the box for board_watch.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/value6mig_cache.lock python3 -I fleet-tools/value6mig_cache.py --max 24 -j 12 >> master/leases/value6mig_cache.out 2>&1
  sleep 180
done

#!/bin/bash
# Harness2 2026-11-29 (3d0fe74): keep master/leases/value6_k.tsv up to date for board_watch.
# 2026-12-02 (Orchestrator): fast measure only (live mode 2, 1-5 s), small batches every 30 s, offerable newest first.
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/value6_cache.lock python3 -I fleet-tools/value6_cache.py -j 10 --max 40 >> master/leases/value6_cache.out 2>&1
  sleep 30
done

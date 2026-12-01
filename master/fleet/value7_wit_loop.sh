#!/bin/bash
# Harness2 2026-11-30 (3787137): keep lst witnesses ready for offerable monotone 7-input tables (box only).
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"
while true; do
  flock -n master/leases/value7_wit.lock python3 -I fleet-tools/value7_wit.py --max 200 >> master/leases/value7_wit.out 2>&1
  sleep 60
done

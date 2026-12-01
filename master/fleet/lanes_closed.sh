#!/bin/bash
# lanes closed off-wave (owner via Orchestrator 2026-11-29 ~10:30): keeps an empty busy-normal* on every free lane so grab.sh leases nothing for lanes. Auto slots and busy-research untouched. Reopen: systemctl --user stop pnp-lanes-closed, then rm the empty busy-normal* files and master/leases/lanes.closed (grab.sh efde446: no handoff to lanes while it exists).
D=$(dirname "$(readlink -f "$0")"); P=$(readlink -f "$D/../../.."); cd "$P"; cd master/leases
while true; do for s in normal normal2 normal3 normal4 normal5 normal6; do [ -e busy-$s ] || : > busy-$s; done; sleep 2; done

---
name: check-fleet
description: Read-only health check, in French, of the pequalnp fleet - is everything running (collector, board loop, cron alerts, disk, memory, remote box, desk) and in which mode (lanes open or closed, auto slots board-only or desk/next, units held, skipped families, last burst, wave likely). Use when the user types /check-fleet.
---

# /check-fleet

Read-only: change nothing, start or stop nothing, take or release no lease, message no session.

1. Run `bash $PENP/fleet-tools/check_fleet.sh`. Each line is `OK|WARN|KO <check> <detail>`, then `MODE ...` lines.
   Exit 0 all OK, 1 a WARN, 2 a KO.
2. Answer in French, short:
   - **Verdict** in one line: "Tout est opérationnel", or what is down.
   - **Problèmes**: each KO / WARN, one line, with who should act (Master: collector, board loop, lanes keeper;
     owner: cron lines, box billing; Harness: a tool error). Skip the section when everything is OK.
   - **Mode**: lanes open or closed, auto slots board-only or with desk/next, units held / capacity (slots and ids),
     skipped families, last burst, whether a wave looks likely (desk >= 1500 offerable).
3. Do not restart anything yourself, even when a check is KO: report it and say who restarts it.

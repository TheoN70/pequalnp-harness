#!/usr/bin/env python3
"""dek_gen.py: Table 2 M >= 14 on Dekelsb's engine, regenerated section by section from the table (Harness4, 2026-11-29).
Sections done so far (each replaces the matching block of a Dekelsb file, so it can be tested on a merged one):
  floor: iroot : Imp [] 0 13 by imp_run over one piece (t, all keys, phase 1) per t < 13, each its own decide
         (48533: every whole piece is false in dek_engine within 8 s; Dekelsb's split by keys is a time choice).
usage: python3 -I dek_gen.py floor <in.lean> <out.lean> [t:blocks,...]   (48533: 0:4,1:4 -> whole file 10:28 / 9.98 GB on the box,
       the same as with Dekelsb's floor; the file's elaboration alone, every decide sorry, is 9.6 GB)
"""
import re, sys
OPT = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

def key_blocks(MM, nb):   # nb blocks of the MM keys; the last carries phase 1 (mFull needs one phase-1 entry)
    ks = list(range(MM)); w = -(-MM // nb)
    bl = [(sum(1 << k for k in ks[i:i + w]), 0) for i in range(0, MM, w)]
    bl[-1] = (bl[-1][0], 1); return bl

def floor_block(MM, L=13, K=12, split=None):
    """one piece list per t; split = {t: number of key blocks} for the heavy t (each block its own decide)"""
    full = (1 << MM) - 1; split = split or {}
    o = []; names = []
    for t in range(L):
        pieces = [(full, 1)] if t not in split else key_blocks(MM, split[t])
        for j, (H, ph) in enumerate(pieces):
            nm = "floorPiece%d" % t if len(pieces) == 1 else "floorPiece%db%d" % (t, j); names.append(nm)
            o.append("def %s : List (ℕ × ℕ × ℕ) := [(%d,0x%x,%d)]" % (nm, t, H, ph))
            o.append(OPT + "lemma %sOk : %s.all (okS cut3 0 %d) = true := by decide +kernel" % (nm, nm, K))
    o.append("def floorPieces := " + " ++ (".join(names) + ")" * (len(names) - 1))
    oks = "%sOk" % names[-1]
    for nm in reversed(names[:-1]): oks = "appS %sOk (%s)" % (nm, oks)
    o.append(OPT + "lemma iroot : Imp [] 0 %d := imp_run floorPieces bounds3 (by decide +kernel) (%s)" % (L, oks))
    return "\n".join(o)

def replace_floor(src, split=None):
    MM = int(re.search(r"^def MM : ℕ := (\d+)$", src, re.M).group(1))
    a = src.index("def floorPiece0 ")
    b = src.index("\n", src.index("lemma iroot : Imp [] 0 13 :="))
    a = src.rfind("\n", 0, a) + 1
    while src[src.rfind("\n", 0, a - 1) + 1:a].startswith("set_option"): a = src.rfind("\n", 0, a - 1) + 1
    return src[:a] + floor_block(MM, split=split) + src[b:]

if __name__ == "__main__":
    cmd, inp, outp = sys.argv[1:4]
    if cmd == "floor":
        sp = {int(x.split(":")[0]): int(x.split(":")[1]) for x in sys.argv[4].split(",")} if len(sys.argv) > 4 else None   # e.g. 1:4
        src = replace_floor(open(inp, encoding="utf-8").read(), sp)
        open(outp, "w", encoding="utf-8").write(src); print("%s: %d bytes" % (outp, len(src.encode())))

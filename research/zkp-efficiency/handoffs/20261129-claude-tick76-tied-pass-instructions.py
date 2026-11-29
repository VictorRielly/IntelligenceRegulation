#!/usr/bin/env python3
"""Tick 76 (queue item 118): the tied-table pass on the Arm SHA-2 instructions.
Standard library only; reads no file. Labels: COUNTED (from the source, cited in the handoff),
MEASURED (a record's figure, cited), DERIVED (arithmetic here), ASSUMED (a rate nobody measured).
"""

# ---- bytes through sha2 in the tied pass (COUNTED from derive.rs, trained_block.rs, load.rs) ----
VOCAB, WIDTH = 131_072, 3_072
CHECKPOINT = 7_698_241_104                    # derive.rs:198-216, whole file (tick 74)
tensor = VOCAB * WIDTH * 2                    # tied tensor, bf16 -> tensor_hash (derive.rs:313)
emb = VOCAB * WIDTH * 2                       # embedding int16 table
head = VOCAB * WIDTH                          # head int8 table
mult = VOCAB * 8                              # head multipliers, i64
assert (tensor, emb, head, mult) == (805_306_368, 805_306_368, 402_653_184, 1_048_576)

streams = {
    "checkpoint, whole file (derive.rs:198-216)": CHECKPOINT,
    "tied tensor again, tensor_hash (derive.rs:313)": tensor,
    "derived embedding, embedding_hash (derive.rs:320)": emb,
    "derived head, head_hash (derive.rs:322)": head,
    "derived multipliers, multiplier_hash (derive.rs:328)": mult,
    "embedding file H1, hash_regular_exact (trained_block.rs:631-633)": emb,
    "head file, hash_regular_exact": head,
    "multipliers file, hash_regular_exact": mult,
}
in_load_export = sum(streams.values())
tables_row = emb                              # H3: read_exact_streamed (classify_cli.rs:380 -> load.rs:135)
print("bytes through sha2 inside load_export:", in_load_export)
assert in_load_export == 10_921_563_728       # tick 74 and the coordinator's cross-check
print("plus the tables row (H3):", tables_row, "-> total", in_load_export + tables_row)

GB = 1e9
soft = 0.51e9          # MEASURED, A21 README: sha2 software, 67 MB word, 16 MB, 1 MB all 0.50-0.51
soft_row = 0.485e9     # MEASURED row: 805,306,368 B in 1.660 s (coordinator's check of tick 74)
ins_lo, ins_hi = 2.21e9, 2.37e9   # MEASURED, A21: 1 MB random 2.21, 16 MB 2.37 (67 MB word 2.31)
print()
print("today (software):   %.1f s at 0.51 GB/s, %.1f s at 0.485 GB/s" % (in_load_export / soft, in_load_export / soft_row))
t_ins_hi = in_load_export / ins_lo
t_ins_lo = in_load_export / ins_hi
print("instructions:       %.2f to %.2f s (2.37 to 2.21 GB/s)  [2.31 GB/s: %.2f s]" % (t_ins_lo, t_ins_hi, in_load_export / 2.31e9))
print("tables row (H3):    %.2f to %.2f s on instructions vs 1.66 s measured" % (tables_row / ins_hi, tables_row / ins_lo))
save_lo = in_load_export / soft - t_ins_hi
save_hi = in_load_export / soft_row - t_ins_lo
print("hash saving:        %.1f to %.1f s a standalone check" % (save_lo, save_hi))

# ---- the per-row compute that is left (COUNTED op counts, ASSUMED rates) ----
block, nblocks = 1024, 3
stages = 10
fly_per_stage = block // 2
addsub_rot = nblocks * stages * fly_per_stage * 2          # 30,720 add/sub per rotation
rot_signs = WIDTH                                          # x *= s
rot_div = WIDTH                                            # x /= sqrt(block) (a division in the source)
rot_ops = addsub_rot + rot_signs + rot_div
quant_div_add_floor = WIDTH * 3                            # value/scale, + 0.5, floor
per_row = {
    "bf16 -> f64 convert": WIDTH,
    "embedding rotation (adds+signs+divs)": rot_ops,
    "f32 round (two converts)": 2 * WIDTH,
    "embedding quantize (div, add, floor)": quant_div_add_floor,
    "head: x * norm": WIDTH,
    "head rotation (adds+signs+divs)": rot_ops,
    "head: max |x| scan": WIDTH,
    "head quantize (div, add, floor)": quant_div_add_floor,
}
ops_row = sum(per_row.values())
divs_row = 2 * rot_div + 2 * WIDTH
adds_row = 2 * addsub_rot
print()
for k, v in per_row.items():
    print("  per row %-42s %7d" % (k, v))
print("per row total FP ops: %d (adds/subs %d, divisions %d)" % (ops_row, adds_row, divs_row))
tot_ops, tot_div, tot_add = ops_row * VOCAB, divs_row * VOCAB, adds_row * VOCAB
print("131,072 rows: %.2f G FP ops, %.2f G divisions, %.2f G add/sub  (402.65 M elements, %.1f ops each)"
      % (tot_ops / 1e9, tot_div / 1e9, tot_add / 1e9, ops_row / WIDTH))
assert tot_div == 1_610_612_736 and tot_add == 8_053_063_680

# rates, all ASSUMED: clock 4.05 GHz (M3 P-core peak), 1 to 2 f64 ops per cycle in the butterflies,
# a division 5 cycles scalar (vector: two lanes), allocations ~12 Vecs of 24 KB a row.
f = 4.05e9
other = tot_ops - tot_div
lo = other / (2 * f) + tot_div * 5 / 2 / f + 12 * VOCAB * 0.2e-6
hi = other / (1 * f) + tot_div * 8 / f + 12 * VOCAB * 1.0e-6
print("compute band from the count, ASSUMED rates: %.1f to %.1f s (alloc %.1f to %.1f s inside)"
      % (lo, hi, 12 * VOCAB * 0.2e-6, 12 * VOCAB * 1.0e-6))
assert hi < 20.0                      # the item's fail line: per-row compute alone over 20 s

# ---- the same quantity from the two records (DERIVED) ----
floor_hash = in_load_export / soft                      # 21.4 s
route_a = (25.4, 26.0)      # coordinator's corrected bottom-up tied remainder (tick 74 check note)
route_b = (28.7, 30.3)      # Amdahl from the two logs
left = (route_a[0] - floor_hash, route_b[1] - floor_hash)
print()
print("hash at 0.51 GB/s: %.1f s; tied remainder 25.4 to 30.3 s => everything else in the pass %.1f to %.1f s"
      % (floor_hash, left[0], left[1]))
print("   (compute, the checkpoint and file reads, allocation; the bottom-up route %.1f to %.1f s, the two-log route %.1f to %.1f s)"
      % (route_a[0] - floor_hash, route_a[1] - floor_hash, route_b[0] - floor_hash, route_b[1] - floor_hash))

# ---- the pass on the instructions ----
tied_new = (t_ins_lo + left[0], t_ins_hi + left[1])
print("tied pass on the instructions, one thread: %.1f to %.1f s (today 25.4 to 30.3 s)" % tied_new)
le_old = 37.88
print("load_export row %.2f s -> %.1f to %.1f s; saving %.1f to %.1f s" % (le_old, le_old - save_hi, le_old - save_lo, save_lo, save_hi))
total_old = 73.8
print("standalone command at one thread %.1f s -> %.1f to %.1f s (%.0f to %.0f%% less)"
      % (total_old, total_old - save_hi, total_old - save_lo, 100 * save_lo / total_old, 100 * save_hi / total_old))
# default pool: row 31.03 s; the hashing is serial there too
print("default-pool row 31.03 s -> %.1f to %.1f s" % (31.03 - save_hi, 31.03 - save_lo))
# H3 as well
print("with the tables row: + %.2f to %.2f s more saved" % (1.66 - tables_row / ins_lo, 1.66 - tables_row / ins_hi))

# ---- what the streaming form would replace: hasher sites in the tied pass (COUNTED) ----
sites = {"derive.rs:198 checkpoint": 1, "derive.rs:308 tensor, embedding, head": 3,
         "derive.rs:327 multiplier": 1, "tied_tables.rs:48 range_hash": 1, "load.rs:135 read_exact_streamed": 1}
print("\nSha256::new() sites in the tied pass:", sum(sites.values()), sites)
print("updates a row in derive.rs: tensor 6144 B, embedding 6144 B, head 3072 B (one small update each)")

#!/usr/bin/env python3
"""Tick 74 (queue item 116): bytes and passes of the standalone checker's three export passes.
Standard library only; reads no file. Every input is a number from code (file:line in the handoff) or a record.
Rates are labelled MEASURED (record) or ASSUMED."""

# --- shapes (installed profile W16R2_SHIELD_T128_H24; d=3072, f=9216, q width 4096, kv width 1024; pads 4096 / 16384)
d, f, q, kv = 3072, 9216, 4096, 1024
dp, fp, qp = 4096, 16384, 4096
L = 26

raw = {
    "wq": q * d, "wk": kv * d, "wv": kv * d, "wo": d * q,
    "gamma_a": d, "gamma_m": d, "wg": d * f, "wu": d * f, "wd": f * d,
}
raw_bytes = sum(raw.values())
pad = {
    "wq": qp * dp, "wk": kv * dp, "wv": kv * dp, "wo": dp * qp,
    "gamma_a": dp, "gamma_m": dp, "wg": dp * fp, "wu": dp * fp, "wd": fp * dp,
}
pad_bytes = sum(pad.values())
print(f"raw int8 bytes a layer      {raw_bytes:>14,}  ({raw_bytes/1e6:.1f} MB)")
print(f"padded int8 bytes a layer   {pad_bytes:>14,}  ({pad_bytes/1e6:.1f} MB)   [A20 README: 243,277,824 at 8B, same d_pad f_pad]")

# --- the tied-table part of the digest pass (derive.rs, tied_tables.rs, trained_block.rs:628-637)
V, W = 131072, 3072
CKPT = 7698241104                      # derive.rs:10 CHECKPOINT_BYTES
emb_file = V * W * 2                   # i16 table
head_file = V * W                      # i8 table
mult_file = V * 8
tensor = V * W * 2                     # bf16 tied tensor
sw_sha = {
    "whole checkpoint file (derive.rs:198-216)": CKPT,
    "tied tensor rows (tensor_hash, :313)": tensor,
    "derived embedding bytes (embedding_hash, :320)": emb_file,
    "derived head bytes (head_hash, :322)": head_file,
    "derived multipliers (multiplier_hash, :328)": mult_file,
    "token_io embedding file (hash_regular_exact, trained_block.rs:633)": emb_file,
    "token_io head file (same)": head_file,
    "token_io multipliers file (same)": mult_file,
}
tot = sum(sw_sha.values())
for k, v in sw_sha.items():
    print(f"  software SHA-256  {v:>16,}  {k}")
print(f"tied part of the digest pass, software SHA-256 bytes: {tot:,} ({tot/1e9:.2f} GB)")
SW = 0.51e9                            # MEASURED A21 README: sha2 crate 0.51 GB/s on this Mac, one thread
print(f"  at 0.51 GB/s [MEASURED, A21 README, same crate]: {tot/SW:.1f} s  of 37.88 s = {100*tot/SW/37.88:.0f}%")
HW = 2.31e9                            # MEASURED A21: Arm SHA-2 instructions in-tree
print(f"  (if it ran on the instructions, 2.31 GB/s: {tot/HW:.1f} s; the tied code calls sha2 directly, not run_sink::a21_sha)")

# classifier tables read (token_io embedding via read_exact_streamed, sha2 streaming, load.rs:135)
read_tbl = emb_file / SW
print(f"tied classifier tables row: the embedding file streamed through sha2 again: {read_tbl:.2f} s  vs 1.66 s measured")
# statement door: emb_digest BLAKE3 over 805 MB
print(f"statement door row: embedding digest BLAKE3 {emb_file/1e9:.2f} GB; measured row 0.44 s -> {emb_file/0.44/1e9:.1f} GB/s implied")

# --- layer loop of the digest pass, one thread, rates from records
SHA_A21 = 2.31e9
B3 = 114.8e-3                          # MEASURED A20: BlockPublic::digest one thread, 8B block (243 MB)
a_layer_hash = raw_bytes / SHA_A21 + pad_bytes / SHA_A21 + B3
print(f"layer hashing in pass A a layer: raw {raw_bytes/SHA_A21*1e3:.0f} ms + padded {pad_bytes/SHA_A21*1e3:.0f} ms + BLAKE3 {B3*1e3:.0f} ms = {a_layer_hash*1e3:.0f} ms (ASSUMED that a21_sha is on in the pinned binary)")
print(f"  x {L} layers = {a_layer_hash*L:.1f} s")

# --- measured rows (results/zk60_verify_1t_installed_20261127/README.md)
A_total, B_total, C_total = 37.88, 11.81, 10.96
print(f"pass B a block {B_total/L*1e3:.0f} ms; pass C a block {C_total/L*1e3:.0f} ms; pass A a layer if all of it were layers {A_total/L*1e3:.0f} ms")
for c in (15, 40):
    reload_ = B_total / L * 1e3 - B3 * 1e3 - c
    layer_a = reload_ + a_layer_hash * 1e3
    print(f"  with a check_for_shape of {c} ms (ASSUMED): reload {reload_:.0f} ms (it holds one check inside), pass A layers {layer_a*L/1e3:.1f} s, tied remainder {A_total - layer_a*L/1e3:.1f} s")

# --- counts of repeated work per block per standalone verify
print()
print("per block, one standalone verify:")
print("  loads from files        : 3  (A full, B reload, C reload; B and C skip the per-array SHA-256 and the padded-word SHA-256s)")
print("  BLAKE3 block digests    : 3  (A of_block, B and C stage_block_is_the_statements)  x 243.3 MB")
print("  check_accuracy_for_shape: 6  (A:1 inside the load; B:2 = load + statement; C:3 = load + statement + verify_core)")
print("  whole-matrix i8::MIN scans of 243.3 MB: 6 (one inside each check_accuracy_for_shape)")
print("  manifest.json read + SHA-256: run_constants 1 + A 1 + B 1 + C 1 = 4 (plus sha256(&mbytes) at :1432 in each load = 3 more)")
print("  weights_vanish_off_support full sets: 3 loads x 2 (new_shaped) + 6 checks x 2 = 18 half-block sets")
bytes_b3 = 3 * pad_bytes * L
print(f"  BLAKE3 bytes over 26 blocks: {bytes_b3/1e9:.2f} GB ; software+instruction SHA over layers: {(raw_bytes+pad_bytes)*L/1e9:.2f} GB")
scans = 6 * pad_bytes * L
print(f"  i8::MIN scan bytes over 26 blocks: {scans/1e9:.2f} GB")

# --- the resident checker: what is repeated per request (verify_classify_run_with over KeptResidentBlocks)
print()
print("resident checker per request, one thread, ASSUMED check cost c per check_for_shape:")
for c in (15, 40):
    per_block = 2 * B3 * 1e3 + 3 * c
    print(f"  c = {c} ms: 26 x (2 x 114.8 + 3 x c) = {26*per_block/1e3:.1f} s   vs 9.62 s of block proof checks [MEASURED, one thread]")
# A26's measured verify-once: 7.3 -> 6.1 s per category (one check + one digest per block removed)
sav = (7.3 - 6.1) / 26 * 1e3
print(f"A26 verify-once [MEASURED, bi1, 3 categories at once, 4 threads each, 6.1 vs 7.3 s]: {sav:.0f} ms a block for one check + one digest")

# --- Amdahl split of the digest pass from the smoke (default pool) and t1a (one thread) logs,
# results/zk60_verify_1t_installed_20261127/raw/{smoke,t1a}.log (same binary, same receipt, same day)
print()
A1, Ad = 37.878, 31.029          # digest pass, one thread / default pool [MEASURED]
B1, Bd = 11.81, 2.046            # pre-header pass, one thread / default pool [MEASURED]
print(f"digest pass: one thread {A1} s, default pool {Ad} s -> only {A1-Ad:.2f} s ({100*(A1-Ad)/A1:.0f}%) shorter")
print(f"pre-header pass: one thread {B1} s, default pool {Bd} s -> {B1/Bd:.1f}x faster")
for s in (4.0, B1 / Bd, 10.0):
    L1 = (A1 - Ad) / (1 - 1 / s)
    T = A1 - L1
    print(f"  if the layer part speeds up {s:.1f}x and the rest is serial: layer part {L1:.1f} s, serial rest {T:.1f} s ({100*T/A1:.0f}% of the pass)")

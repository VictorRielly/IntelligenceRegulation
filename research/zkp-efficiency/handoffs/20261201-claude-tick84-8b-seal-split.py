#!/usr/bin/env python3
"""Tick 84 (item 140): arithmetic behind the 8B seal split and lever pricing.
Standard library only; reads no file. Every input is a number copied from a record named in the handoff."""

# --- v2 stream, two lanes, 48 timed requests (D86_8B_STAGE3_V2_MATCHED_RESULT.json), seconds
S, B, I, H, F = 3.034778, 0.375060, 0.333630, 0.00005, 3.298632
GAP2 = 3.530060            # mean completion gap, two lanes
STEADY2 = 35.696598        # steady proved positions/s, two lanes
PURE2 = 128 / GAP2
print(f"two lanes: lane occupancy S+B+I+H+F = {S+B+I+H+F:.4f} s, /2 = {(S+B+I+H+F)/2:.4f} s (gap {GAP2})")
print(f"steady / pure-cadence ratio, 2 lanes = {STEADY2/PURE2:.4f}")
print(f"forks-only rate = {128/F:.2f} pos/s")

# --- lanes measurement (D86_8B_LANES_RESULT.md)
lanes = {
    2: dict(steady=35.70, S=3.035, B=0.375, I=0.334, F=3.299, gap=3.530, gpu=0.906, rss=36.38),
    3: dict(steady=37.79, S=3.144, B=0.497, I=0.419, F=3.326, gap=3.321, gpu=0.929, rss=43.75),
    4: dict(steady=37.65, S=3.128, B=0.539, I=0.404, F=3.340, gap=3.334, gpu=0.932, rss=53.42),
}
for n, d in lanes.items():
    occ = d["S"] + d["B"] + d["I"] + d["F"]
    print(f"{n} lanes: occupancy/n = {occ/n:.3f} s vs gap {d['gap']}; max(F, occ/n) = {max(d['F'], occ/n):.3f}; "
          f"device-busy s per request = gap*GPU busy = {d['gap']*d['gpu']:.3f}; steady/pure = {d['steady']/(128/d['gap']):.4f}")
print(f"RSS per added lane: 2->3 {lanes[3]['rss']-lanes[2]['rss']:.2f} GiB, 3->4 {lanes[4]['rss']-lanes[3]['rss']:.2f} GiB")

# --- priced seal saving d (seconds of S per request, in the stream), two lanes
# gap(d) = max(F, GAP2 - d/2); steady(d) = STEADY2 * GAP2 / gap(d)   [priced, not measured]
print("\nTWO-LANE PRICING (priced, not measured): d = seconds taken off S in the stream")
need = 2 * (GAP2 - F)
print(f"d that reaches the fork floor: {need:.3f} s ({need/S*100:.1f}% of S, {need/(S+B+I)*100:.1f}% of S+B+I)")
for d in (0.05, 0.10, 0.20, 0.30, 0.463, 0.60):
    g = max(F, GAP2 - d / 2)
    print(f"  d = {d:5.3f} s -> gap {g:.3f} s, steady {STEADY2*GAP2/g:6.2f} pos/s, factor {1611.55/(STEADY2*GAP2/g):5.2f}x, gain {STEADY2*GAP2/g/STEADY2*100-100:+.1f}%")
print(f"  floor at 2 lanes: steady {STEADY2*GAP2/F:.2f} pos/s (3-lane measured: 37.79)")

# --- seal split (Batch 8, synthetic 32-layer W16R2 8B T128 H24 stack, solo, 2.183 s; sampler shares at that scale)
b8 = dict(
    weight_scan_build=0.128, norm_a_zero_etc=0.018,           # group (b) (0.146 total)
    middle_c=0.531, device_wait_d=0.440,
    cs3_repeated_check=0.349, cs3_hist_cols=0.250, cs3_other=0.128,
    assign_with=0.302, pad_true_words=0.036,
)
tot = 2.183
print("\nSEAL SPLIT (Batch 8 shares, synthetic stack, solo):")
s = sum(b8.values())
print(f"  parts sum {s:.3f} vs pass {tot} (diff {tot - s:+.3f})")
gone = b8["cs3_repeated_check"] + b8["weight_scan_build"]
stay = tot - gone
print(f"  not run in the v2 overlay (public_checked = true, build_accuracy without the weight scan): {gone:.3f} s")
print(f"  block loop that remains: {stay:.3f} s")
solo_overlay = 2.085644     # gate (d), trained, one request, nothing else running
print(f"  overlay solo seal {solo_overlay} s -> unattributed residual {solo_overlay - stay:.3f} s ({(solo_overlay-stay)/solo_overlay*100:.1f}%)")
stretch = S / solo_overlay
print(f"  stream / solo stretch = {stretch:.3f}")
print(f"  A33 measured patched solo pass (synthetic): 1.906 s; A33 saving 0.275 s")
par = b8["cs3_hist_cols"] + b8["cs3_other"] + b8["assign_with"]
print(f"  parallel-region content that more threads could cut: {par:.3f} s solo; halved at best -> {par/2:.3f} s solo, x{stretch:.2f} = {par/2*stretch:.3f} s in the stream (upper bound)")
chain = b8["middle_c"] + b8["norm_a_zero_etc"] + b8["device_wait_d"]
print(f"  dependency-chain content (b rest + c + d): {chain:.3f} s solo")

# --- fork thread-time (Stage 2 gate d, trained 8B, one request, six workers)
core_sum, wall = 18.871316, 3.387436
commits, rounds, disp = 3.384611, 7.606952, 10.991563
print("\nFORK THREAD-TIME (summed over six workers, solo):")
print(f"  commits {commits/core_sum*100:.1f}%  sumcheck rounds {rounds/core_sum*100:.1f}%  rest (host) {(core_sum-disp)/core_sum*100:.1f}% = {core_sum-disp:.3f} thread-s")
print(f"  dispatch check commit+rounds = {commits+rounds:.3f} vs {disp:.3f}")
print(f"  worker utilisation over fork wall = {core_sum/(6*wall)*100:.1f}%  (capacity {6*wall:.2f} thread-s)")
print(f"  32 forks over 6 workers = {32/6:.2f} waves; last wave has {32 - 5*6} forks")
print(f"  host share as wall at six workers = {(core_sum-disp)/6:.3f} s of {wall} s")

# --- 3B GPU phase split shares (measured, 26 blocks, one request resident, solo)
shares = dict(domain_slots_14_18=48.33, commit_h=12.21, commit_a=11.63, witness_wprod=11.14, other_prover_slots=6.39, gathers_open_folds=6.20, slot_19_tab=3.71, endpoints=0.39)
print("\n3B phase shares sum:", round(sum(shares.values()), 2))

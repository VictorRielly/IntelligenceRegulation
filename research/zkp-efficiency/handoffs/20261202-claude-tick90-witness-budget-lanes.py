"""Tick 90 (queue item 142): does the 32 GiB witness budget trip at four lanes at 8B?
Standard library only, no file read, runs in under a second.

Part 1 (DERIVED): bytes per block and per request at 8B from the plane census of
W16R2_8B_T128_H24 (results/zk60_effplan_20261105/census.log:218-228) and the padded
domain sizes; the overlay's estimate_witness_bytes adds 64 KiB a block.
Part 2 (DERIVED, a model): an event simulation of the overlay's retention budget at N lanes
with the measured phase times of the lanes record (tick 84's table), request by request.
"""
GIB = 1 << 30

# ---- part 1: bytes per block --------------------------------------------------
planes = dict(T=4, Ht=2, L=2, D=19, Q=6, Kv=6, S=8, F=9)   # Tab planes (15) are empty Vecs
words = dict(T=128, Ht=32 * 128, L=1 << 14, D=1 << 19, Q=1 << 19, Kv=1 << 17, S=1 << 19, F=1 << 21)
# T and Ht are not lifted; every other domain is at least 2^log_cols = 2^14 (shape.rs:2484-2489, layout `Dom` lift)
total_words = sum(planes[d] * words[d] for d in planes)
plane_bytes = 8 * total_words
est = plane_bytes + 64 * 1024                    # estimate_witness_bytes, patch line 1545-1547
print(f"words a block {total_words:,}; plane bytes {plane_bytes:,} (3B cache record: 296,030,208)")
print(f"estimate a block {est:,} B = {est/2**20:.3f} MiB; a request (32 blocks) {32*est:,} B = {32*est/GIB:.3f} GiB")
cap = 32 * GIB
blocks_cap = cap // est
print(f"budget {cap:,} B holds {blocks_cap} blocks = {blocks_cap/32:.3f} requests")
for n in range(1, 7):
    print(f"  crude bound, {n} requests all fully held: {n*32*est/GIB:6.2f} GiB  {'TRIPS' if n*32 > blocks_cap else 'fits'}")

# ---- part 2: the model ---------------------------------------------------------
# phase times from tick 84's table (lanes record); lanes 5 and 6 reuse the 4-lane figures (ASSUMED)
P = {
    2: dict(S=3.035, B=0.375, I=0.334, F=3.299),
    3: dict(S=3.144, B=0.497, I=0.419, F=3.326),
    4: dict(S=3.128, B=0.539, I=0.404, F=3.340),
}
P[5] = P[6] = P[4]
L = 32

def run(n, R=400):
    p = P[n]
    S, BI, F = p["S"], p["B"] + p["I"], p["F"]
    lane_free = [0.0] * n
    seal_free = 0.0
    prove_free = 0.0
    seal_start = []; seal_end = []; f_start = []; f_end = []
    for q in range(R):
        t0 = max(lane_free[q % n], seal_free)
        t1 = t0 + S
        seal_free = t1
        ready = t1 + BI
        fs = max(ready, prove_free)
        fe = fs + F
        prove_free = fe
        lane_free[q % n] = fe             # the lane thread is free once leave_prove has run
        seal_start.append(t0); seal_end.append(t1); f_start.append(fs); f_end.append(fe)
    ev = []
    for q in range(R):
        for k in range(L):
            ev.append((seal_start[q] + (k + 1) * S / L, 1, q, k))   # retention attempt after block k is sealed
            ev.append((f_start[q] + k * F / L, 0, q, k))            # feeder reaches block k: budget released
    ev.sort()
    live = 0; peak = 0; held = {}; miss = [0] * R
    for t, kind, q, k in ev:
        if kind == 1:
            if (live + 1) * est <= cap:
                live += 1; held[(q, k)] = True
            else:
                miss[q] += 1
        else:
            if held.pop((q, k), False):
                live -= 1
        peak = max(peak, live)
    mid = range(2 * R // 3, R - 3)   # the last third: the queue needs about 40 requests to reach its lane-limited steady state
    gaps = [f_start[q + 1] - f_start[q] for q in mid]
    waits = [f_start[q] - (seal_end[q] + BI) for q in mid]
    return peak, [miss[q] for q in mid], sum(gaps) / len(gaps), sum(waits) / len(waits)

print("\nlanes | peak counted blocks | GiB  | blocks not retained a request (steady) | model gap s | mean wait of a sealed request for the turn s")
for n in range(2, 7):
    pk, miss, gap, wait = run(n)
    print(f"{n:5d} | {pk:19d} | {pk*est/GIB:5.2f} | min {min(miss):2d} mean {sum(miss)/len(miss):5.2f} max {max(miss):2d} | {gap:6.3f} | {wait:6.3f}")

# ---- the stall that would trip four lanes --------------------------------------
S4, F4 = P[4]["S"], P[4]["F"]
spare = blocks_cap - 3 * 32
print(f"\nfour lanes: three full requests held leave {spare} blocks; a fourth sealing request reaches the cap after "
      f"{spare/32*S4:.2f} s of sealing with no release")
# ---- price of a rebuild ---------------------------------------------------------
per_block_solo = 2.085644 / 32
per_block_stream = 3.034778 / 32
per_feed = F4 / 32
print(f"seal per block solo {per_block_solo*1e3:.1f} ms, in the stream {per_block_stream*1e3:.1f} ms; one block's feed interval {per_feed*1e3:.1f} ms")
for m in (3, 9):   # steady mean misses a request at five and six lanes (table above)
    print(f"  {m} rebuilt blocks: {m*per_block_solo:.2f} to {m*per_block_stream:.2f} s of seal-pool work moved into the fork phase "
          f"({100*m*per_block_solo/F4:.0f} to {100*m*per_block_stream/F4:.0f}% of the 3.340 s fork wall if none of it overlapped)")
# weight-product device time a block (3B record 0.289 s / 26 blocks; ASSUMED the same at 8B)
dev = 0.289 / 26
for m in (3, 9):
    print(f"  device part of {m} rebuilds: {m*dev:.3f} s ({100*m*dev/F4:.1f}% of fork wall)")

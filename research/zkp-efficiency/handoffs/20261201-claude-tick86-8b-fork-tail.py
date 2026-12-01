#!/usr/bin/env python3
"""Tick 86 (item 141): the 8B fork tail. Standard library only; reads no file.
Inputs copied from results/zk60_agy_b6b_speed_20261129/d86_8b/D86_8B_STAGE2_V2_QUALIFICATION.json (gate d)
and results/zk60_claude_8b_lanes_20261201/D86_8B_LANES_RESULT.md / tick 84's script."""
import heapq

core = [0.786878,0.786788,0.786245,0.785699,0.785784,0.783545,0.62019,0.616777,0.616511,0.626661,0.617067,0.609517,
        0.546166,0.527892,0.545831,0.536423,0.534479,0.526463,0.563287,0.562074,0.562562,0.556397,0.546318,0.542724,
        0.499366,0.504045,0.502335,0.553637,0.544995,0.545633,0.376852,0.372175]
WALL = 3.387436; W = 6
assert len(core) == 32
S = sum(core)
print(f"sum of fork cores {S:.3f} s; mean {S/32:.4f}; wall {WALL}; utilisation {S/(W*WALL)*100:.1f}%")
print(f"idle worker-seconds in the window = {W*WALL-S:.3f} (= {(W*WALL-S)/W:.3f} s of wall at {W} workers)")

# greedy list schedule: the feeder hands fork k to the first free worker (sync_channel(0), workers pull)
free = [(0.0, w) for w in range(W)]; heapq.heapify(free)
fin = []; start = []
for k, d in enumerate(core):
    t, w = heapq.heappop(free); start.append(t); fin.append(t + d); heapq.heappush(free, (t + d, w))
sim = max(fin)
print(f"greedy schedule: wall {sim:.3f} (record {WALL}; difference {WALL-sim:+.3f} = dispatch, feed and thread joins)")
last_start = max(start)
ends = sorted(w_t for w_t, _ in free)
print(f"last fork starts at {last_start:.3f}; worker finish times {[round(x,3) for x in ends]}")
tail_idle = sum(sim - e for e in ends)
print(f"worker-seconds idle after each worker's last fork (inside the simulated wall): {tail_idle:.3f} = {tail_idle/W:.3f} s of wall = {tail_idle/W/WALL*100:.1f}% of fork wall")
# idle strictly after the queue is empty (after last_start): workers that finish before the last start are not idle-by-queue yet
q_idle = sum(sim - max(e, last_start) for e in ends)
print(f"worker-seconds idle after the queue is empty (t >= {last_start:.3f}): {q_idle:.3f} = {q_idle/W:.3f} s of wall ({q_idle/W/WALL*100:.1f}%)")

# waves: per-wave means of the measured cores (forks 0-5, 6-11, ... 30-31)
waves = [core[i:i+6] for i in range(0, 32, 6)]
print("wave means:", [round(sum(x)/len(x), 3) for x in waves], "sizes:", [len(x) for x in waves])
print("sum of wave maxima:", round(sum(max(x) for x in waves), 3))

# steady throughput from the middle waves (forks 12..29: three full waves of six in lockstep order)
mid = core[12:30]; mid_mean = sum(mid)/len(mid)
per_fork_wall_steady = mid_mean / W
print(f"middle forks 12-29: mean core {mid_mean:.3f} s at six concurrent -> {per_fork_wall_steady:.4f} s of wall per fork")
tail_cores = core[30:]; tail_wall = max(tail_cores)
tail_ideal = 2 * per_fork_wall_steady
print(f"last two forks: {tail_wall:.3f} s of wall at two concurrent vs {tail_ideal:.3f} s at the steady rate -> excess {tail_wall - tail_ideal:.3f} s ({(tail_wall - tail_ideal)/WALL*100:.1f}% of fork wall)")
first = core[:6]; first_excess = max(first) - mid_mean
print(f"first six forks: wall {max(first):.3f} s vs one steady wave {mid_mean:.3f} -> ramp excess {first_excess:.3f} s ({first_excess/WALL*100:.1f}%)")
print(f"flat steady-rate model for 32 forks: {32*per_fork_wall_steady:.3f} s vs {WALL}: total excess {WALL-32*per_fork_wall_steady:.3f} s")

# device headroom bound (stream, trained, lanes record): gap x GPU busy
for n, gap, busy, F in ((2, 3.530, 0.906, 3.299), (3, 3.321, 0.929, 3.326), (4, 3.334, 0.932, 3.340)):
    dev = gap*busy
    print(f"{n} lanes: device-busy {dev:.3f} s a request, headroom to the gap {gap-dev:.3f} s ({(gap-dev)/gap*100:.1f}% of gap); forks {F}")

# priced ceiling at three lanes: gap cannot go below device-busy 3.085; tail excess alone
gap3, busy3 = 3.321, 0.929; floor = gap3*busy3
tail_ex = tail_wall - tail_ideal
for label, d in (("tail only (ceiling)", tail_ex), ("tail + ramp (ceiling)", tail_ex + first_excess), ("one third of tail", tail_ex/3)):
    g = max(floor, gap3 - d)
    print(f"  {label}: d = {d:.3f} s -> gap {g:.3f} s, {128/g:.2f} pos/s (measured 37.79 = {128/gap3:.2f} pure), gain {gap3/g*100-100:+.1f}%")
# one worker count change: the size of the last wave for W workers
print("last wave size by worker count:", {w: (32 % w or w) for w in (4,5,6,7,8,10,16)})

#!/usr/bin/env python3
"""Summary script for the 1-pass traced W16R2_8B stream (trace_of1r81.*.tsv.xz)."""
import lzma
import re
import statistics
import sys
from collections import defaultdict
from pathlib import Path


def kind_of(r):
    tag, det = r[0], r[1]
    if tag == "batch":
        m = re.search(r"slot\s*(\d+)", det)
        return f"slot {m.group(1)}" if m else f"batch:{det[:20]}"
    if tag == "commit":
        m = re.search(r"rows=(\d+)", det)
        return f"commit {m.group(1)}" if m else f"commit:{det[:20]}"
    if tag == "spfold":
        m = re.search(r"rows=(\d+)", det)
        return f"spfold {m.group(1)}" if m else f"spfold:{det[:20]}"
    if tag == "wprod":
        return f"wprod:{det}"
    return f"{tag}:{det[:24]}"


def short_kind(r):
    tag, det = r[0], r[1]
    if tag == "batch":
        m = re.search(r"slot\s*(\d+)", det)
        return f"slot{int(m.group(1)):02d}" if m else "batch"
    if tag == "commit":
        m = re.search(r"rows=(\d+)", det)
        return f"commit{m.group(1)}" if m else "commit"
    if tag == "spfold":
        m = re.search(r"rows=(\d+)", det)
        return f"spfold{m.group(1)}" if m else "spfold"
    return tag


def gpu_busy_stats(sub, w0, w1, label):
    ev = []
    for r in sub:
        gs, ge = r[6], r[7]
        if gs <= 0 or ge <= 0 or ge < gs:
            continue
        a, b = max(gs, w0), min(ge, w1)
        if b > a:
            ev.append((a, 1))
            ev.append((b, -1))
    ev.sort()
    cur = 0
    prev = w0
    dur = defaultdict(float)
    for t, d in ev:
        if t > prev:
            dur[min(cur, 4)] += t - prev
        cur += d
        prev = t
    if w1 > prev:
        dur[min(cur, 4)] += w1 - prev
    tot = w1 - w0
    busy = tot - dur[0]
    print(f"OCCUPANCY {label} (dur={tot:.3f} s): busy={busy:.3f} s ({100*busy/tot:.1f}%), empty={dur[0]:.3f} s ({100*dur[0]/tot:.1f}%)"
          f" | L0={100*dur[0]/tot:.1f}% L1={100*dur[1]/tot:.1f}% L2={100*dur[2]/tot:.1f}% L3={100*dur[3]/tot:.1f}% L4+={100*dur[4]/tot:.1f}%")


def main():
    raw = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent / "raw"
    xz_path = next((raw / "traces").glob("*.tsv.xz"))
    lines = lzma.decompress(xz_path.read_bytes()).decode().splitlines()
    rows = []
    bad_ts = []
    for idx, l in enumerate(lines[1:], 2):
        p = l.split("\t")
        r = (p[0], p[1], int(p[2]), int(p[3]), float(p[4]), float(p[5]), float(p[6]), float(p[7]), float(p[8]))
        if r[6] <= 0 or r[7] <= 0 or r[7] < r[6]:
            bad_ts.append((idx, r[0], r[1], r[6], r[7]))
        rows.append(r)
    print(f"FILE {xz_path.name}: {len(rows)} CBs, bad_gpu_ts={len(bad_ts)}")
    for b in bad_ts:
        print(f"  bad_ts line {b[0]}: {b[1]} {b[2]} gs={b[3]} ge={b[4]}")
    rows_s = sorted(rows, key=lambda r: r[4])
    t0 = next(rows_s[i][4] for i in range(1, len(rows_s)) if rows_s[i][4] - rows_s[i - 1][8] > 1.5)
    p0 = [r for r in rows_s if r[4] >= t0 - 0.001]
    print(f"PASS0: {len(p0)} CBs, span={max(r[8] for r in p0) - t0:.3f} s")

    # Completions[1..6] steady window from log: 8.620 .. 24.343 s; prover req[1..6]: 5.302 .. 24.100 s
    gpu_busy_stats(p0, t0 + 8.620, t0 + 24.343, "ALL_CBs completions[1..6]")
    gpu_busy_stats([r for r in p0 if r[0] != "wprod"], t0 + 8.620, t0 + 24.343, "PROVER_CBs completions[1..6]")
    gpu_busy_stats([r for r in p0 if r[0] == "wprod"], t0 + 8.620, t0 + 24.343, "SEALING_CBs completions[1..6]")
    gpu_busy_stats([r for r in p0 if r[0] != "wprod"], t0 + 5.302, t0 + 24.100, "PROVER_CBs req[1..6]")

    n_blk = sum(1 for r in p0 if r[0] == "commit" and "rows=2504" in r[1])
    kind_e, kind_q = defaultdict(list), defaultdict(list)
    for r in p0:
        if r[6] <= 0 or r[7] <= 0 or r[7] < r[6]:
            continue
        k = kind_of(r)
        kind_e[k].append((r[7] - r[6]) * 1000.0)
        kind_q[k].append(max(0.0, r[6] - r[5]) * 1000.0)
    print(f"\nPER-BLOCK DEVICE TIME BY KIND (n_blk={n_blk}):")
    pe = pq = we = wq = 0.0
    for k, vs in sorted(kind_e.items(), key=lambda kv: -sum(kv[1])):
        se = sum(vs) / n_blk
        sq = sum(kind_q[k]) / n_blk
        if k.startswith("wprod"):
            we += se
            wq += sq
        else:
            pe += se
            pq += sq
        print(f"  {k:34s}: n={len(vs):4d} e/blk={se:6.2f} ms (med={statistics.median(vs):5.2f}) q/blk={sq:6.2f} ms")
    print(f"TOTAL PROVER: e={pe:.2f} ms/blk ({pe*32/1000:.3f} s/req), q={pq:.2f} ms/blk")
    print(f"TOTAL SEALING (wprod): e={we:.2f} ms/blk ({we*32/1000:.3f} s/req), q={wq:.2f} ms/blk")

    # Per-fork consecutive blocks on the 6 D55 fork threads (identified dynamically as threads with >= 30 A-commits)
    a_by_th = defaultdict(int)
    for r in p0:
        if short_kind(r) == "commit2504":
            a_by_th[r[2]] += 1
    fork_ths = sorted(th for th, c in a_by_th.items() if c >= 30)
    gap_sums = defaultdict(list)
    spans, es, qs, hosts = [], [], [], []
    for th in fork_ths:
        tr = sorted([r for r in p0 if r[2] == th], key=lambda r: r[4])
        idxs = [i for i, r in enumerate(tr) if short_kind(r) == "commit2504"]
        for bi in range(len(idxs)):
            i0 = idxs[bi]
            i1 = idxs[bi + 1] if bi + 1 < len(idxs) else len(tr)
            blk = tr[i0:i1]
            if len(blk) < 15:
                continue
            has_next = (bi + 1 < len(idxs)) and (tr[i1][4] - blk[-1][8] < 0.25)
            in_g = 0.0
            for j in range(len(blk) - 1):
                g = max(0.0, blk[j + 1][4] - blk[j][8]) * 1000.0
                in_g += g
                gap_sums[f"{short_kind(blk[j])}->{short_kind(blk[j+1])}"].append(g)
            if has_next:
                g = max(0.0, tr[i1][4] - blk[-1][8]) * 1000.0
                gap_sums[f"{short_kind(blk[-1])}->{short_kind(tr[i1])} (inter-blk)"].append(g)
                spans.append((tr[i1][4] - blk[0][4]) * 1000.0)
                es.append(sum((r[7] - r[6]) * 1000.0 for r in blk if r[7] >= r[6] > 0))
                qs.append(sum(max(0.0, r[6] - r[5]) * 1000.0 for r in blk if r[6] > 0))
                enc = sum(max(0.0, r[5] - r[4]) * 1000.0 for r in blk)
                hosts.append(enc + in_g + g)
    print(f"\nPER-FORK CONSECUTIVE BLOCKS (n={len(spans)}, forks={fork_ths}):")
    print(f"  period mean={statistics.mean(spans):.1f} ms (med={statistics.median(spans):.1f}), gpu_e={statistics.mean(es):.1f} ms, gpu_q={statistics.mean(qs):.1f} ms, host={statistics.mean(hosts):.1f} ms")
    print("TOP HOST GAPS (mean ms):")
    for k, vs in sorted(gap_sums.items(), key=lambda kv: -statistics.mean(kv[1]))[:12]:
        if len(vs) >= 20:
            print(f"  {k:36s}: n={len(vs):3d} mean={statistics.mean(vs):6.2f} ms med={statistics.median(vs):6.2f} ms")


if __name__ == "__main__":
    main()

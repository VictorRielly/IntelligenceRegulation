"""Analyze per-slot Metal GPU command-buffer timestamps for a 3B W16R2 resident service request.

Reads the test-only A27 GPU trace TSV produced with `d80_3b_gpu_phase_trace_test_only.patch`
(exact Metal `GPUStartTime`/`GPUEndTime` plus explicit `phase` scopes and Mach `host_time_s()`
request/block event brackets) and emits:
  1. Bounded JSON report (`D80_3B_GPU_PHASE_SPLIT.json`, zero home-path leaks).
  2. Concise human-readable phase table reporting measured per-phase GPU-s of this single
     resident request directly, with scaling to D65's 2.267 s/request kept as a separate
     explicitly-labelled ASSUMED share-transfer step.

Enforces strict admission:
  - One monotonic request/prove bracket strictly excluding service startup buffers;
  - Exact contiguous block start/end pairs (0..expected_blocks-1);
  - Nonempty timed GPU work with exact A/H commit census and zero untagged buffers by default;
  - Passing terminal GPU guard record (`--guard-json`);
  - Resident service NDJSON telemetry (`--serve-log`): `serve-start` (W16R2, 1 lane, 8 lane
    threads, 16 GiB witness budget), `served` (`status == "proved"`, 1 `loaded`, 28 contiguous
    nested `segment`s, 1 `proved`, 0 `refused`), and `serve-end` (`requests == 1, accepted == 1,
    other == 0`). Also supports standalone `--cli-log`.

Standard library only. Does not build or execute any prover.
"""

import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import re
import statistics
import sys


SLOT_RE = re.compile(r"^slot\s+(\d+)\s+\(([^)]+)\)")
BLOCK_EVT_RE = re.compile(r"^(block_start|block_end)\s+k=(\d+)$")

W16R2_RUN_PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16r2-dev-only/2"
EXPECTED_WITNESS_CACHE_BYTES = 16 * (1 << 30)

# Reference figures from D80_INSTALLED_GPU_SCREEN.txt (SHA-256 53286444...)
# for separate explicitly-labelled comparison (ASSUMED / borrowed 8B proxy).
D65_BUSY_S_PER_REQ = 2.267170
D65_PROVED_POS_PER_REQ = 128
D80_BORROWED_8B_PROXY_S = {
    "commit_a": 0.411,
    "commit_h": 0.317,
    "domain_slots_14_18": 1.054,
    "slot_19_tab": 0.079,
    "other_prover_plus_endpoints_gathers": 0.268,
    "witness_wprod": 0.137,
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def sha256_file(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def parse_trace(tsv_path):
    """Parse A27 GPU trace TSV (9-column legacy or 10-column phase-scoped)."""
    raw = Path(tsv_path).read_text()
    lines = [ln for ln in raw.splitlines() if ln.strip()]
    require(len(lines) >= 2, "trace TSV has no data rows")
    header = lines[0].split("\t")
    require(
        header[:9] == ["tag", "detail", "thread", "queue", "begin", "committed", "gpu_start", "gpu_end", "done"],
        f"unexpected trace TSV header: {header}",
    )
    has_phase = len(header) >= 10 and header[9] == "phase"
    events = []
    buffers = []
    for lineno, ln in enumerate(lines[1:], start=2):
        cols = ln.split("\t")
        if has_phase and len(cols) == 9:
            cols.append("")
        require(len(cols) >= (10 if has_phase else 9), f"malformed TSV line {lineno}: {cols}")
        tag = cols[0]
        detail = cols[1]
        thread = int(cols[2])
        queue = int(cols[3])
        begin = float(cols[4])
        committed = float(cols[5])
        gpu_start = float(cols[6])
        gpu_end = float(cols[7])
        done = float(cols[8])
        phase = cols[9] if has_phase else ""
        rec = dict(
            tag=tag,
            detail=detail,
            thread=thread,
            queue=queue,
            begin=begin,
            committed=committed,
            gpu_start=gpu_start,
            gpu_end=gpu_end,
            done=done,
            phase=phase,
        )
        if tag == "event":
            events.append(rec)
        else:
            require(
                gpu_start > 0.0 and gpu_end >= gpu_start,
                f"invalid GPU timestamps on line {lineno}: start={gpu_start} end={gpu_end}",
            )
            buffers.append(rec)
    return dict(has_phase=has_phase, events=events, buffers=buffers)


def classify_buffer(rec):
    """Classify one completed Metal command buffer into (bucket, group, meta).

    Explicit thread-local `phase` scopes take precedence over generic Metal tags
    so endpoint-phase buffers are never misattributed to block sumcheck slots.
    """
    tag = rec["tag"]
    detail = rec["detail"]
    phase = rec["phase"]
    queue = rec["queue"]

    if tag == "wprod" or queue == 99:
        return "witness_wprod", "witness_wprod", {}

    if phase == "block.commit_a":
        return "commit_a", "commit_a", {"tag": tag}
    if phase == "block.commit_h":
        return "commit_h", "commit_h", {"tag": tag}

    if phase == "block.open_a":
        if tag == "gather":
            return "open_a_gather", "gathers_and_open_folds", {"tag": tag, "op": "gather"}
        if tag in ("spfold", "devfold"):
            return f"open_a_{tag}", "gathers_and_open_folds", {"tag": tag, "op": tag}
        return f"open_a_{tag}", "gathers_and_open_folds", {"tag": tag}

    if phase == "block.open_h":
        if tag == "gather":
            return "open_h_gather", "gathers_and_open_folds", {"tag": tag, "op": "gather"}
        if tag in ("spfold", "devfold"):
            return f"open_h_{tag}", "gathers_and_open_folds", {"tag": tag, "op": tag}
        return f"open_h_{tag}", "gathers_and_open_folds", {"tag": tag}

    # Explicit endpoint/boundary scopes take precedence over generic sumcheck tags.
    if phase.startswith("endpoint."):
        sub = phase[len("endpoint."):]
        return f"endpoint_{sub}_{tag}", "endpoints_and_boundaries", {"tag": tag, "phase": phase}

    if phase == "seal_chain":
        return f"seal_chain_{tag}", "witness_wprod", {"tag": tag}

    if phase == "block.slots":
        m = SLOT_RE.match(detail)
        if m:
            slot_id = int(m.group(1))
            slot_name = re.sub(r"[^a-zA-Z0-9]+", "_", m.group(2).strip()).strip("_").lower()
            bucket = f"slot_{slot_id:02d}_{slot_name}" if slot_name else f"slot_{slot_id:02d}"
            if 14 <= slot_id <= 18:
                group = "domain_slots_14_18"
            elif slot_id == 19:
                group = "slot_19_tab"
            else:
                group = "other_prover_slots"
            return bucket, group, {"slot": slot_id, "slot_name": m.group(2), "tag": tag}
        if tag == "tables":
            return "slot_tables_sync", "other_prover_slots", {"tag": tag}
        return f"slot_unlabelled_{tag}", "other_prover_slots", {"tag": tag}

    return f"untagged_{tag}", "untagged", {"tag": tag, "phase": phase, "detail": detail[:60]}


def sweep_window(records, win_start, win_end, key_fn):
    """Exact sweep-line interval union and 1/d equal-split attribution inside [win_start, win_end]."""
    require(win_end > win_start, f"non-positive window [{win_start}, {win_end}]")
    wall_s = win_end - win_start
    clipped = []
    for rec in records:
        a = max(rec["gpu_start"], win_start)
        b = min(rec["gpu_end"], win_end)
        if b > a:
            clipped.append((a, b, key_fn(rec), rec["gpu_end"] - rec["gpu_start"]))

    pts = []
    for idx, (a, b, lbl, _raw_span) in enumerate(clipped):
        pts.append((a, 1, idx, lbl))
        pts.append((b, -1, idx, lbl))
    pts.sort(key=lambda x: (x[0], x[1]))

    active = {}
    busy_union_s = 0.0
    max_depth = 0
    weighted_depth_s = 0.0
    equal_split = defaultdict(float)
    own_active = defaultdict(int)
    own_union = defaultdict(float)
    sum_spans = defaultdict(float)
    counts = defaultdict(int)
    raw_spans_ms = defaultdict(list)

    for a, b, lbl, raw_span in clipped:
        sum_spans[lbl] += b - a
        counts[lbl] += 1
        raw_spans_ms[lbl].append(raw_span * 1e3)

    prev_t = None
    i = 0
    n = len(pts)
    while i < n:
        t = pts[i][0]
        if prev_t is not None and t > prev_t:
            dt = t - prev_t
            depth = len(active)
            if depth > 0:
                busy_union_s += dt
                weighted_depth_s += dt * depth
                if depth > max_depth:
                    max_depth = depth
                share = dt / depth
                for lbl in active.values():
                    equal_split[lbl] += share
                for lbl, c in own_active.items():
                    if c > 0:
                        own_union[lbl] += dt
        while i < n and pts[i][0] == t:
            _, delta, idx, lbl = pts[i]
            if delta == 1:
                active[idx] = lbl
                own_active[lbl] += 1
            else:
                active.pop(idx, None)
                own_active[lbl] -= 1
            i += 1
        prev_t = t

    total_split = sum(equal_split.values())
    require(
        abs(total_split - busy_union_s) <= 1e-9 * max(1.0, busy_union_s),
        f"equal-split conservation failed: {total_split} vs {busy_union_s}",
    )

    items = {}
    for lbl in sorted(counts):
        spans = sorted(raw_spans_ms[lbl])
        p95_idx = (95 * len(spans) + 99) // 100 - 1
        items[lbl] = dict(
            buffers=counts[lbl],
            sum_spans_ms=round(sum_spans[lbl] * 1e3, 4),
            own_union_ms=round(own_union[lbl] * 1e3, 4),
            equal_split_ms=round(equal_split[lbl] * 1e3, 4),
            equal_split_s=round(equal_split[lbl], 6),
            equal_split_ms_per_pos=round(equal_split[lbl] * 1e3 / D65_PROVED_POS_PER_REQ, 5),
            pct_of_gpu_union=round((100.0 * equal_split[lbl] / busy_union_s) if busy_union_s > 0 else 0.0, 3),
            median_span_ms=round(statistics.median(spans), 4),
            p95_span_ms=round(spans[p95_idx], 4),
        )

    return dict(
        wall_s=round(wall_s, 6),
        gpu_busy_union_s=round(busy_union_s, 6),
        host_only_idle_s=round(max(0.0, wall_s - busy_union_s), 6),
        gpu_busy_pct=round((100.0 * busy_union_s / wall_s) if wall_s > 0 else 0.0, 3),
        sum_of_spans_s=round(sum(sum_spans.values()), 6),
        max_depth=max_depth,
        mean_depth_while_busy=round((weighted_depth_s / busy_union_s) if busy_union_s > 0 else 0.0, 4),
        total_buffers=len(clipped),
        breakdown=items,
    )


def extract_windows(events, expected_blocks):
    """Extract and strictly validate one monotonic request/prove bracket and exact contiguous block pairs."""
    seen = defaultdict(list)
    block_starts = defaultdict(list)
    block_ends = defaultdict(list)
    caller = None

    for ev in events:
        d = ev["detail"]
        t = ev["begin"]
        require(t > 0.0, f"non-positive event timestamp for {d}")
        if d.startswith("req_start"):
            seen["req_start"].append(t)
            if "caller=" in d:
                caller = d.split("caller=", 1)[1].split()[0]
        elif d in (
            "req_end",
            "seal_chain_start",
            "seal_chain_end",
            "seal_input_start",
            "seal_input_end",
            "prove_run_start",
            "prove_run_end",
            "in_c_start",
            "in_c_end",
            "out_c_start",
            "out_c_end",
        ):
            seen[d].append(t)
        else:
            m = BLOCK_EVT_RE.match(d)
            require(m is not None, f"unrecognized event marker: {d}")
            kind, k = m.group(1), int(m.group(2))
            if kind == "block_start":
                block_starts[k].append(t)
            else:
                block_ends[k].append(t)

    for key in ("req_start", "req_end", "prove_run_start", "prove_run_end"):
        require(len(seen[key]) == 1, f"expected exactly 1 `{key}` event, got {len(seen[key])}")

    req_s, req_e = seen["req_start"][0], seen["req_end"][0]
    pr_s, pr_e = seen["prove_run_start"][0], seen["prove_run_end"][0]
    require(
        req_s <= pr_s < pr_e <= req_e,
        f"non-monotonic request/prove bracket: req=[{req_s},{req_e}] prove=[{pr_s},{pr_e}]",
    )

    win = dict(caller=caller or "unknown", request=(req_s, req_e), prove_run=(pr_s, pr_e))
    for stem in ("seal_chain", "seal_input", "in_c", "out_c"):
        starts = seen[stem + "_start"]
        ends = seen[stem + "_end"]
        require(len(starts) == len(ends) and len(starts) in (0, 1), f"unmatched `{stem}` event count: {len(starts)}/{len(ends)}")
        if starts:
            s, e = starts[0], ends[0]
            require(req_s <= s <= e <= req_e, f"stage `{stem}` [{s},{e}] outside request [{req_s},{req_e}]")
            win[stem] = (s, e)

    require(expected_blocks >= 1, "expected_blocks must be >= 1")
    expected_keys = list(range(expected_blocks))
    require(
        sorted(block_starts.keys()) == expected_keys and sorted(block_ends.keys()) == expected_keys,
        f"expected exact contiguous block pairs 0..{expected_blocks-1}; "
        f"starts={sorted(block_starts.keys())} ends={sorted(block_ends.keys())}",
    )

    block_windows = {}
    prev_end = win["in_c"][1] if "in_c" in win else pr_s
    if "in_c" in win:
        require(pr_s <= win["in_c"][0] <= win["in_c"][1] <= pr_e, "in_c bracket outside prove_run")
    for k in expected_keys:
        require(
            len(block_starts[k]) == 1 and len(block_ends[k]) == 1,
            f"expected exactly 1 start and 1 end for block {k}, got {len(block_starts[k])}/{len(block_ends[k])}",
        )
        bs, be = block_starts[k][0], block_ends[k][0]
        require(
            prev_end <= bs < be <= pr_e,
            f"non-monotonic block {k} bracket [{bs},{be}] after {prev_end} within prove_run [{pr_s},{pr_e}]",
        )
        block_windows[k] = (bs, be)
        prev_end = be

    if "out_c" in win:
        require(
            prev_end <= win["out_c"][0] <= win["out_c"][1] <= pr_e,
            f"out_c bracket {win['out_c']} not ordered after final block end {prev_end} within prove_run",
        )

    win["blocks"] = block_windows
    return win


def _check_inner_prove_events(event_lines, expected_blocks, require_segments=True):
    loaded, proved, refused, segments = [], [], [], []
    for ln in event_lines:
        if not isinstance(ln, str) or not ln.startswith("{"):
            continue
        try:
            obj = json.loads(ln)
        except json.JSONDecodeError:
            continue
        ev = obj.get("event")
        if ev == "loaded":
            loaded.append(obj)
        elif ev == "proved":
            proved.append(obj)
        elif ev == "refused":
            refused.append(obj)
        elif ev == "segment":
            segments.append(obj)

    require(len(refused) == 0, f"prove events contain {len(refused)} refusal(s)")
    require(len(loaded) == 1, f"expected exactly 1 loaded event, got {len(loaded)}")
    require(len(proved) == 1, f"expected exactly 1 proved event, got {len(proved)}")
    ld, pr = loaded[0], proved[0]
    require(
        ld.get("run_profile") == W16R2_RUN_PROFILE,
        f"unexpected run_profile: {ld.get('run_profile')!r} != {W16R2_RUN_PROFILE!r}",
    )
    require(ld.get("blocks") == expected_blocks, f"loaded blocks {ld.get('blocks')} != expected {expected_blocks}")
    expected_segs = expected_blocks + 2
    require(pr.get("segments") == expected_segs, f"proved segments {pr.get('segments')} != expected {expected_segs}")
    if require_segments or segments:
        require(
            [s.get("index") for s in segments] == list(range(expected_segs)),
            f"expected contiguous nested segments 0..{expected_segs-1}, got {[s.get('index') for s in segments]}",
        )
    require(int(pr.get("receipt_bytes", 0)) > 0, "proved receipt_bytes must be > 0")
    require(float(pr.get("prove_seconds", 0.0)) > 0.0, "proved prove_seconds must be > 0")
    require(float(pr.get("total_seconds", 0.0)) > 0.0, "proved total_seconds must be > 0")
    require(int(pr.get("whole_run_floor_bits", 0)) >= 97, "whole_run_floor_bits must be >= 97")
    return dict(
        loaded_events=len(loaded),
        proved_events=len(proved),
        refused_events=len(refused),
        segment_events=len(segments),
        run_profile=ld["run_profile"],
        blocks=ld["blocks"],
        segments=pr["segments"],
        trained_statement_identity=ld.get("trained_statement_identity"),
        receipt_bytes=pr["receipt_bytes"],
        prove_seconds=pr["prove_seconds"],
        total_seconds=pr["total_seconds"],
        verdict=pr.get("verdict"),
        whole_run_floor_bits=pr["whole_run_floor_bits"],
    )


def check_cli_log(cli_log_path, expected_blocks):
    """Verify standalone CLI log at installed W16R2."""
    inner = _check_inner_prove_events(Path(cli_log_path).read_text().splitlines(), expected_blocks, require_segments=False)
    return dict(mode="standalone-cli", cli_log_sha256=sha256_file(cli_log_path), **inner)


def check_serve_log(serve_log_path, expected_blocks, *, expected_lanes=1, expected_threads=8, expected_witness_bytes=EXPECTED_WITNESS_CACHE_BYTES):
    """Verify resident service NDJSON output: serve-start, 1/1 served with 28 nested segments, serve-end."""
    starts, served, ends, refused = [], [], [], []
    for ln in Path(serve_log_path).read_text().splitlines():
        if not ln.startswith("{"):
            continue
        try:
            obj = json.loads(ln)
        except json.JSONDecodeError:
            continue
        ev = obj.get("event")
        if ev == "serve-start":
            starts.append(obj)
        elif ev == "served":
            served.append(obj)
        elif ev == "serve-end":
            ends.append(obj)
        elif ev == "refused":
            refused.append(obj)

    require(len(refused) == 0, f"serve log contains {len(refused)} top-level refusal(s)")
    require(len(starts) == 1, f"expected 1 serve-start event, got {len(starts)}")
    require(len(served) == 1, f"expected 1 served event, got {len(served)}")
    require(len(ends) == 1, f"expected 1 serve-end event, got {len(ends)}")

    st, sv, en = starts[0], served[0], ends[0]
    require(st.get("command") == "classify-serve", f"unexpected serve command: {st.get('command')!r}")
    require(st.get("run_profile") == W16R2_RUN_PROFILE, f"serve-start profile mismatch: {st.get('run_profile')!r}")
    require(st.get("blocks") == expected_blocks, f"serve-start blocks {st.get('blocks')} != {expected_blocks}")
    require(st.get("lanes") == expected_lanes, f"serve-start lanes {st.get('lanes')} != {expected_lanes}")
    require(st.get("lane_threads") == expected_threads, f"serve-start lane_threads {st.get('lane_threads')} != {expected_threads}")
    require(
        st.get("witness_cache_bytes") == expected_witness_bytes,
        f"serve-start witness_cache_bytes {st.get('witness_cache_bytes')} != {expected_witness_bytes}",
    )

    require(sv.get("status") == "proved", f"served status {sv.get('status')!r} != 'proved'")
    require(isinstance(sv.get("events"), list), "served record must embed nested `events` list")
    inner = _check_inner_prove_events(sv["events"], expected_blocks, require_segments=True)
    require(
        inner["trained_statement_identity"] == st.get("trained_statement_identity"),
        "nested trained_statement_identity differs from serve-start",
    )

    require(
        en.get("requests") == 1 and en.get("accepted") == 1 and en.get("other") == 0,
        f"serve-end must report 1/1 accepted, got {en}",
    )

    return dict(
        mode="resident-serve",
        serve_log_sha256=sha256_file(serve_log_path),
        lanes=st["lanes"],
        lane_threads=st["lane_threads"],
        witness_cache_bytes=st["witness_cache_bytes"],
        startup_seconds=st.get("startup_seconds"),
        served_seconds=sv.get("seconds"),
        requests=en["requests"],
        accepted=en["accepted"],
        **inner,
    )


def check_guard_json(guard_json_path):
    """Verify passing terminal GPU guard record without copying local paths."""
    g = json.loads(Path(guard_json_path).read_bytes())
    require(g.get("class") == "gpu", f"expected guard class 'gpu', got {g.get('class')!r}")
    require(
        g.get("exit") == 0 and g.get("child_rc") == 0,
        f"non-zero guard exit={g.get('exit')} child_rc={g.get('child_rc')}",
    )
    for bad in ("guard_killed", "guard_error", "hard_killed", "refused"):
        require(not g.get(bad), f"guard reported terminal fault `{bad}`={g.get(bad)!r}")
    return dict(
        guard_sha256=sha256_file(guard_json_path),
        run_id=g.get("run_id"),
        guard_class=g.get("class"),
        child_wall_seconds=g.get("child_wall_seconds"),
        peak_rss_gib=g.get("peak_rss_gib"),
        peak_vram_mib=g.get("peak_vram_mib"),
    )


def analyze(
    tsv_path,
    *,
    serve_log_path=None,
    cli_log_path=None,
    guard_json_path=None,
    expected_blocks=26,
    allow_untagged=False,
    require_complete_telemetry=False,
):
    require(not (serve_log_path and cli_log_path), "pass at most one of --serve-log or --cli-log")
    if require_complete_telemetry:
        require(
            (serve_log_path is not None or cli_log_path is not None) and guard_json_path is not None,
            "complete telemetry requires --serve-log (or --cli-log) and --guard-json",
        )

    parsed = parse_trace(tsv_path)
    require(parsed["has_phase"], "trace TSV must include the test-only 10th `phase` column")
    win = extract_windows(parsed["events"], expected_blocks)

    req_s, req_e = win["request"]
    pr_s, pr_e = win["prove_run"]

    req_bufs = []
    prover_bufs = []
    excluded_before_req = 0
    excluded_after_req = 0
    untagged_count = 0
    for rec in parsed["buffers"]:
        if rec["gpu_end"] <= req_s:
            excluded_before_req += 1
            continue
        if rec["gpu_start"] >= req_e:
            excluded_after_req += 1
            continue
        bucket, group, meta = classify_buffer(rec)
        if group == "untagged":
            untagged_count += 1
        enriched = {**rec, "bucket": bucket, "group": group, "meta": meta}
        req_bufs.append(enriched)
        if group != "witness_wprod" and rec["gpu_end"] > pr_s and rec["gpu_start"] < pr_e:
            prover_bufs.append(enriched)

    if not allow_untagged:
        require(untagged_count == 0, f"found {untagged_count} untagged Metal command buffers in request window")

    full_by_group = sweep_window(req_bufs, req_s, req_e, lambda r: r["group"])
    full_by_bucket = sweep_window(req_bufs, req_s, req_e, lambda r: r["bucket"])
    prover_by_group = sweep_window(prover_bufs, pr_s, pr_e, lambda r: r["group"])
    prover_by_bucket = sweep_window(prover_bufs, pr_s, pr_e, lambda r: r["bucket"])

    require(
        full_by_group["total_buffers"] > 0 and full_by_group["gpu_busy_union_s"] > 0.0,
        "empty timed GPU trace in request window",
    )
    require(
        prover_by_group["total_buffers"] > 0 and prover_by_group["gpu_busy_union_s"] > 0.0,
        "empty timed prover GPU trace in prove_run window",
    )
    a_commits = prover_by_group["breakdown"].get("commit_a", {}).get("buffers", 0)
    h_commits = prover_by_group["breakdown"].get("commit_h", {}).get("buffers", 0)
    require(
        a_commits == expected_blocks and h_commits == expected_blocks,
        f"expected {expected_blocks} A and {expected_blocks} H commit buffers, got A={a_commits} H={h_commits}",
    )

    open_ops = {"gather_ms": 0.0, "gather_buffers": 0, "spfold_ms": 0.0, "spfold_buffers": 0}
    for bname, entry in prover_by_bucket["breakdown"].items():
        if bname.endswith("_gather"):
            open_ops["gather_ms"] += entry["equal_split_ms"]
            open_ops["gather_buffers"] += entry["buffers"]
        elif bname.endswith("_spfold"):
            open_ops["spfold_ms"] += entry["equal_split_ms"]
            open_ops["spfold_buffers"] += entry["buffers"]
    open_ops["gather_ms"] = round(open_ops["gather_ms"], 4)
    open_ops["spfold_ms"] = round(open_ops["spfold_ms"], 4)

    block_rows = []
    for k, (bs, be) in sorted(win["blocks"].items()):
        blk_bufs = [r for r in prover_bufs if r["gpu_end"] > bs and r["gpu_start"] < be]
        sw = sweep_window(blk_bufs, bs, be, lambda r: r["group"])
        require(sw["total_buffers"] > 0 and sw["gpu_busy_union_s"] > 0.0, f"block {k} had zero timed GPU buffers")
        block_rows.append(
            dict(
                block=k,
                wall_ms=round((be - bs) * 1e3, 3),
                gpu_busy_union_ms=round(sw["gpu_busy_union_s"] * 1e3, 3),
                host_only_idle_ms=round(sw["host_only_idle_s"] * 1e3, 3),
                buffers=sw["total_buffers"],
                groups_equal_split_ms={g: v["equal_split_ms"] for g, v in sw["breakdown"].items()},
            )
        )

    cold_vs_warm = None
    if len(block_rows) >= 2:
        b0 = block_rows[0]
        warm = block_rows[1:]
        warm_groups = sorted({g for r in warm for g in r["groups_equal_split_ms"]})
        cold_vs_warm = dict(
            blocks_measured=len(block_rows),
            block_0=b0,
            warm_blocks_count=len(warm),
            warm_median_wall_ms=round(statistics.median(r["wall_ms"] for r in warm), 3),
            warm_median_gpu_union_ms=round(statistics.median(r["gpu_busy_union_ms"] for r in warm), 3),
            warm_mean_gpu_union_ms=round(statistics.mean(r["gpu_busy_union_ms"] for r in warm), 3),
            warm_extrapolated_26_blocks_gpu_s=round(
                statistics.mean(r["gpu_busy_union_ms"] for r in warm) * expected_blocks * 1e-3, 4
            ),
            warm_group_mean_ms={
                g: round(statistics.mean(r["groups_equal_split_ms"].get(g, 0.0) for r in warm), 4)
                for g in warm_groups
            },
        )

    full_u_ms = full_by_group["gpu_busy_union_s"] * 1e3

    def grp_ms(tbl, name):
        return tbl["breakdown"].get(name, {}).get("equal_split_ms", 0.0)

    measured_full_rows_ms = {
        "commit_a": grp_ms(full_by_group, "commit_a"),
        "commit_h": grp_ms(full_by_group, "commit_h"),
        "domain_slots_14_18": grp_ms(full_by_group, "domain_slots_14_18"),
        "slot_19_tab": grp_ms(full_by_group, "slot_19_tab"),
        "other_prover_plus_endpoints_gathers": (
            grp_ms(full_by_group, "other_prover_slots")
            + grp_ms(full_by_group, "gathers_and_open_folds")
            + grp_ms(full_by_group, "endpoints_and_boundaries")
        ),
        "witness_wprod": grp_ms(full_by_group, "witness_wprod"),
    }
    borrowed_total = sum(D80_BORROWED_8B_PROXY_S.values())
    comparison_vs_d80_proxy = {}
    for k, borrowed_s in D80_BORROWED_8B_PROXY_S.items():
        m_ms = measured_full_rows_ms[k]
        m_share = (100.0 * m_ms / full_u_ms) if full_u_ms > 0 else 0.0
        b_share = 100.0 * borrowed_s / borrowed_total
        scaled_d65_s = D65_BUSY_S_PER_REQ * (m_share / 100.0)
        comparison_vs_d80_proxy[k] = dict(
            measured_1req_equal_split_s=round(m_ms * 1e-3, 6),
            measured_1req_equal_split_ms=round(m_ms, 3),
            measured_1req_pct_of_full_gpu_union=round(m_share, 2),
            borrowed_8b_proxy_s_per_req=borrowed_s,
            borrowed_8b_proxy_pct=round(b_share, 2),
            share_delta_pp=round(m_share - b_share, 2),
            assumed_share_transfer_d65_s_per_req=round(scaled_d65_s, 4),
            assumed_share_transfer_d65_ms_per_pos=round(scaled_d65_s * 1e3 / D65_PROVED_POS_PER_REQ, 3),
        )

    service_meta = (
        check_serve_log(serve_log_path, expected_blocks)
        if serve_log_path is not None
        else (check_cli_log(cli_log_path, expected_blocks) if cli_log_path is not None else None)
    )
    guard_meta = check_guard_json(guard_json_path) if guard_json_path is not None else None

    stage_walls_s = {}
    for k in ("request", "seal_chain", "seal_input", "prove_run", "in_c", "out_c"):
        if k in win:
            stage_walls_s[k] = round(win[k][1] - win[k][0], 6)

    result = dict(
        scope=(
            "Single installed-profile (W16R2) 3B resident-service request Metal command-buffer GPU "
            "phase split (GPUStartTime/GPUEndTime, equal-split attribution, excluding service startup). "
            "Primary tables report this request's MEASURED per-phase GPU-seconds directly; the separate "
            "`assumed_share_transfer_d65_*` section applies this 1-lane request's shares to D65's "
            "measured 2.267 s/request 6-lane busy total as an explicit ASSUMED share-transfer step."
        ),
        trace_sha256=sha256_file(tsv_path),
        caller=win["caller"],
        expected_blocks=expected_blocks,
        measured_blocks=len(block_rows),
        excluded_startup_buffers=excluded_before_req,
        excluded_post_request_buffers=excluded_after_req,
        untagged_buffers=untagged_count,
        stage_wall_seconds=stage_walls_s,
        full_request_window=full_by_group,
        full_request_buckets=full_by_bucket,
        prove_run_window=prover_by_group,
        prove_run_buckets=prover_by_bucket,
        opening_gpu_ops_prover_window=open_ops,
        cold_block0_vs_warm_blocks=cold_vs_warm,
        assumed_share_transfer_vs_d80_borrowed_8b_proxy=comparison_vs_d80_proxy,
        service_summary=service_meta,
        guard_summary=guard_meta,
    )
    dumped = json.dumps(result, indent=2, sort_keys=True)
    require(not re.search(r"/(?:Users|private|tmp)/", dumped), "output JSON must contain zero local paths")
    return result


def render_table(res):
    lines = []
    lines.append("# 3B Installed W16R2 Measured Metal GPU Phase Split (Resident 1-Request Trace)")
    lines.append(
        f"Caller: `{res['caller']}` | Blocks: `{res['measured_blocks']}` | "
        f"Excluded startup buffers: `{res['excluded_startup_buffers']}` | "
        f"Untagged buffers: `{res['untagged_buffers']}`"
    )
    fr = res["full_request_window"]
    pr = res["prove_run_window"]
    lines.append(
        f"Full request wall: `{fr['wall_s']:.3f} s` | GPU busy union: `{fr['gpu_busy_union_s']:.3f} s` "
        f"({fr['gpu_busy_pct']:.1f}%) | Host-only idle: `{fr['host_only_idle_s']:.3f} s` | "
        f"Buffers: `{fr['total_buffers']}` | Mean depth while busy: `{fr['mean_depth_while_busy']:.2f}`"
    )
    lines.append(
        f"Prove-run window wall: `{pr['wall_s']:.3f} s` | Prover GPU busy union: `{pr['gpu_busy_union_s']:.3f} s` "
        f"({pr['gpu_busy_pct']:.1f}%) | Host-only idle: `{pr['host_only_idle_s']:.3f} s` | "
        f"Buffers: `{pr['total_buffers']}`"
    )
    lines.append("")
    lines.append("## 1. Measured Per-Phase GPU Time of This Request (Full Request: Prover + Witness, MEASURED)")
    lines.append("| group | buffers | sum spans (ms) | equal-split (s) | equal-split (ms) | ms/pos | % of request GPU U |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for g, v in sorted(fr["breakdown"].items(), key=lambda kv: -kv[1]["equal_split_ms"]):
        lines.append(
            f"| {g} | {v['buffers']} | {v['sum_spans_ms']:.2f} | {v['equal_split_s']:.4f} | "
            f"{v['equal_split_ms']:.2f} | {v['equal_split_ms_per_pos']:.3f} | {v['pct_of_gpu_union']:.2f}% |"
        )
    lines.append("")
    lines.append("## 2. Detailed Per-Slot & Per-Phase Buckets (Prove-Run Window, MEASURED)")
    lines.append("| bucket | buffers | sum spans (ms) | equal-split (ms) | median (ms) | p95 (ms) | % of prover U |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for b, v in sorted(res["prove_run_buckets"]["breakdown"].items(), key=lambda kv: -kv[1]["equal_split_ms"]):
        lines.append(
            f"| {b} | {v['buffers']} | {v['sum_spans_ms']:.2f} | {v['equal_split_ms']:.2f} | "
            f"{v['median_span_ms']:.3f} | {v['p95_span_ms']:.3f} | {v['pct_of_gpu_union']:.2f}% |"
        )
    lines.append("")
    lines.append("## 3. Separate Labelled Scaling Step: ASSUMED Share-Transfer to D65 2.267 s/request vs Borrowed 8B Proxy")
    lines.append(
        "| phase | 3B 1-req MEASURED (s) | 3B 1-req share (%) | 8B proxy ASSUMED (%) | delta (pp) | "
        "ASSUMED share-transfer @ D65 2.267s (s/req) | ASSUMED share-transfer (ms/pos) |"
    )
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    for k, v in res["assumed_share_transfer_vs_d80_borrowed_8b_proxy"].items():
        lines.append(
            f"| {k} | {v['measured_1req_equal_split_s']:.4f} | {v['measured_1req_pct_of_full_gpu_union']:.2f}% | "
            f"{v['borrowed_8b_proxy_pct']:.2f}% | {v['share_delta_pp']:+.2f} | "
            f"{v['assumed_share_transfer_d65_s_per_req']:.3f} | {v['assumed_share_transfer_d65_ms_per_pos']:.2f} |"
        )
    cw = res.get("cold_block0_vs_warm_blocks")
    if cw:
        lines.append("")
        lines.append(
            f"Cold block 0 GPU union: `{cw['block_0']['gpu_busy_union_ms']:.2f} ms` (wall `{cw['block_0']['wall_ms']:.2f} ms`) "
            f"vs Warm blocks 1..{cw['blocks_measured']-1} median GPU union: `{cw['warm_median_gpu_union_ms']:.2f} ms` "
            f"(mean `{cw['warm_mean_gpu_union_ms']:.2f} ms`, ×{res['expected_blocks']} = `{cw['warm_extrapolated_26_blocks_gpu_s']:.3f} s`)."
        )
    return "\n".join(lines) + "\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("trace_tsv", type=Path)
    p.add_argument("--serve-log", type=Path, default=None)
    p.add_argument("--cli-log", type=Path, default=None)
    p.add_argument("--guard-json", type=Path, default=None)
    p.add_argument("--out-json", type=Path, default=None)
    p.add_argument("--out-md", type=Path, default=None)
    p.add_argument("--expected-blocks", type=int, default=26)
    p.add_argument("--allow-untagged", action="store_true")
    p.add_argument("--require-complete", action="store_true")
    args = p.parse_args()
    res = analyze(
        args.trace_tsv,
        serve_log_path=args.serve_log,
        cli_log_path=args.cli_log,
        guard_json_path=args.guard_json,
        expected_blocks=args.expected_blocks,
        allow_untagged=args.allow_untagged,
        require_complete_telemetry=args.require_complete,
    )
    md = render_table(res)
    if args.out_json:
        args.out_json.write_text(json.dumps(res, indent=2, sort_keys=True) + "\n")
    if args.out_md:
        args.out_md.write_text(md)
    sys.stdout.write(md)


if __name__ == "__main__":
    main()

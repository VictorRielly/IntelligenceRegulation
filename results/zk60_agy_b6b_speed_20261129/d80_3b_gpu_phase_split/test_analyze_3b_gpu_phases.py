"""Portable unit tests for analyze_3b_gpu_phases.py and stage_3b_gpu_phase_split.py.

Does not build or run any native prover.
"""

import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import analyze_3b_gpu_phases as mod
import stage_3b_gpu_phase_split as stg


HEADER = "tag\tdetail\tthread\tqueue\tbegin\tcommitted\tgpu_start\tgpu_end\tdone\tphase"


def row(tag, detail, t0, t1, phase, *, thread=0, queue=0):
    return f"{tag}\t{detail}\t{thread}\t{queue}\t{t0:.7f}\t{t0:.7f}\t{t0:.7f}\t{t1:.7f}\t{t1:.7f}\t{phase}"


def evt(name, t, phase=""):
    return row("event", name, t, t, phase)


def make_synthetic_trace(
    *,
    blocks=2,
    include_untagged=False,
    drop_last_block_end=False,
    empty_device=False,
    include_endpoint_batch=False,
    dup_req_start=False,
    include_startup_buffers=False,
):
    lines = [HEADER]
    if include_startup_buffers:
        # Service startup work strictly before req_start must be excluded, not attributed or refused!
        lines.append(row("other", "startup-probe", 95.000, 95.050, ""))
    lines.append(evt("req_start caller=fast", 100.000))
    if dup_req_start:
        lines.append(evt("req_start caller=fast", 100.005))
    lines.append(evt("seal_chain_start", 100.010))
    if not empty_device:
        lines.append(row("wprod", "t=128 k=3072 n=3072 in_out=0", 100.020, 100.050, "seal_chain.wprod", thread=1, queue=99))
        lines.append(row("wprod", "t=128 k=3072 n=3072 in_out=0", 100.040, 100.070, "seal_chain.wprod", thread=2, queue=99))
    lines.append(evt("seal_chain_end", 100.100))

    lines.append(evt("seal_input_start", 100.110))
    if not empty_device:
        lines.append(row("commit", "rows=37 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", 100.120, 100.122, "endpoint.seal_input"))
    lines.append(evt("seal_input_end", 100.130))

    lines.append(evt("prove_run_start", 100.200))
    lines.append(evt("in_c_start", 100.210))
    if not empty_device:
        lines.append(row("commit", "rows=38 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", 100.220, 100.223, "endpoint.in_c.boundary_b0"))
        lines.append(row("commit", "rows=24 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", 100.225, 100.228, "endpoint.in_c.commit_a"))
        lines.append(row("gather", "rows=24 nn=131072 cols=275", 100.230, 100.231, "endpoint.in_c.open_a"))
        if include_endpoint_batch:
            lines.append(row("batch", "slot 14 (D zero-check) at W16R2: synthetic", 100.232, 100.235, "endpoint.in_c.commit_a"))
    lines.append(evt("in_c_end", 100.240))

    for k in range(blocks):
        base = 100.300 + k * 0.500
        lines.append(evt(f"block_start k={k}", base))
        if not empty_device:
            lines.append(row("commit", "rows=38 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", base + 0.005, base + 0.006, "endpoint.boundary_commit"))
            a_dur = 0.020 if k == 0 else 0.014
            h_dur = 0.018 if k == 0 else 0.014
            lines.append(row("commit", "rows=2504 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", base + 0.010, base + 0.010 + a_dur, "block.commit_a"))
            lines.append(row("commit", "rows=2606 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", base + 0.040, base + 0.040 + h_dur, "block.commit_h"))
            t = base + 0.070
            for sid, sname, dur in [
                (0, "norm_a", 0.002),
                (14, "D zero-check", 0.014),
                (15, "Q zero-check", 0.006),
                (16, "KV zero-check", 0.003),
                (17, "softmax zero-check", 0.008),
                (18, "F zero-check", 0.022),
                (19, "TAB helper", 0.004),
                (23, "DD accuracy", 0.003),
            ]:
                det = f"slot {sid} ({sname}) at W16R2: 12 tables (6 base), 20 nodes, 4 terms | k=12 sc=fast"
                lines.append(row("batch", det, t, t + dur, "block.slots"))
                t += dur + 0.001
            lines.append(row("spfold", "rows=2504 active=200 nnz=500 n=16384 q=275 k=4 blocks=8", t, t + 0.002, "block.open_a"))
            lines.append(row("gather", "rows=2504 nn=131072 cols=275", t + 0.003, t + 0.004, "block.open_a"))
            lines.append(row("spfold", "rows=2606 active=180 nnz=400 n=16384 q=275 k=4 blocks=8", t + 0.005, t + 0.007, "block.open_h"))
            lines.append(row("gather", "rows=2606 nn=131072 cols=275", t + 0.008, t + 0.009, "block.open_h"))
            lines.append(row("gather", "rows=38 nn=131072 cols=275", t + 0.010, t + 0.0105, "endpoint.boundary_open"))
            if include_untagged and k == blocks - 1:
                lines.append(row("commit", "rows=999 log_n=14 log_nn=17 zk=275 keyed=1", t + 0.012, t + 0.013, ""))
        if not (drop_last_block_end and k == blocks - 1):
            lines.append(evt(f"block_end k={k}", base + 0.250))

    tail = 100.300 + blocks * 0.500
    lines.append(evt("out_c_start", tail))
    if not empty_device:
        lines.append(row("commit", "rows=16 log_n=14 log_nn=17 zk=275 keyed=1 frs=1", tail + 0.010, tail + 0.012, "endpoint.out_c.commit_a"))
        lines.append(row("gather", "rows=38 nn=131072 cols=275", tail + 0.015, tail + 0.016, "endpoint.out_c.open_boundary"))
    lines.append(evt("out_c_end", tail + 0.030))
    lines.append(evt("prove_run_end", tail + 0.050))
    lines.append(evt("req_end", tail + 0.100))
    return "\n".join(lines) + "\n"


def make_inner_events(*, blocks=2, profile=mod.W16R2_RUN_PROFILE, proved=True, refused=False, segments=None, drop_nested_seg=False):
    rows = [
        json.dumps(
            dict(
                event="loaded",
                run_profile=profile,
                blocks=blocks,
                trained_statement_identity="aa" * 32,
            )
        )
    ]
    nseg = (blocks + 2) if segments is None else segments
    for k in range(nseg):
        if drop_nested_seg and k == nseg - 1:
            continue
        rows.append(json.dumps(dict(event="segment", index=k, bytes=1024, elapsed_seconds=0.1)))
    if proved:
        rows.append(
            json.dumps(
                dict(
                    event="proved",
                    segments=nseg,
                    receipt_bytes=669_561_472,
                    prove_seconds=3.21,
                    total_seconds=4.56,
                    verdict="safe",
                    whole_run_floor_bits=97,
                )
            )
        )
    if refused:
        rows.append(json.dumps(dict(event="refused", error="refused")))
    return rows


def make_serve_log(
    *,
    blocks=2,
    lanes=1,
    lane_threads=8,
    witness_cache_bytes=mod.EXPECTED_WITNESS_CACHE_BYTES,
    status="proved",
    accepted=1,
    profile=mod.W16R2_RUN_PROFILE,
    drop_nested_seg=False,
):
    inner = make_inner_events(blocks=blocks, profile=profile, proved=(status == "proved"), refused=(status != "proved"), drop_nested_seg=drop_nested_seg)
    rows = [
        json.dumps(
            dict(
                event="serve-start",
                command="classify-serve",
                run_profile=profile,
                blocks=blocks,
                trained_statement_identity="aa" * 32,
                lanes=lanes,
                lane_threads=lane_threads,
                witness_cache_bytes=witness_cache_bytes,
                startup_seconds=1.5,
            )
        ),
        json.dumps(
            dict(
                event="served",
                command="classify-serve",
                request=0,
                id="d80-3b-phase-1req",
                status=status,
                lane=0,
                queued_seconds=0.0,
                seconds=4.56,
                events=inner,
            )
        ),
        json.dumps(
            dict(
                event="serve-end",
                command="classify-serve",
                requests=1,
                accepted=accepted,
                other=1 - accepted,
                seconds=6.1,
            )
        ),
    ]
    return "\n".join(rows) + "\n"


def make_guard(*, exit_code=0, guard_class="gpu", killed=None):
    return json.dumps(
        dict(
            run_id="abcd1234ef56",
            **{"class": guard_class},
            exit=exit_code,
            child_rc=exit_code,
            guard_killed=killed,
            guard_error=None,
            hard_killed=None,
            refused=None,
            child_wall_seconds=12.3,
            peak_rss_gib=18.5,
            peak_vram_mib=3600,
        )
    )


class TestAnalyze3bGpuPhases(unittest.TestCase):
    def test_resident_serve_exact_union_startup_excluded_and_guard_pass(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            p = td / "trace.tsv"
            s = td / "serve.log"
            g = td / "serve.json"
            p.write_text(make_synthetic_trace(blocks=2, include_startup_buffers=True))
            s.write_text(make_serve_log(blocks=2))
            g.write_text(make_guard())
            res = mod.analyze(p, serve_log_path=s, guard_json_path=g, expected_blocks=2, require_complete_telemetry=True)
            self.assertEqual(res["excluded_startup_buffers"], 1)
            self.assertEqual(res["untagged_buffers"], 0)
            self.assertEqual(res["measured_blocks"], 2)
            self.assertEqual(res["service_summary"]["mode"], "resident-serve")
            self.assertEqual(res["service_summary"]["accepted"], 1)
            self.assertEqual(res["service_summary"]["segment_events"], 4)
            self.assertEqual(res["service_summary"]["lanes"], 1)
            self.assertEqual(res["service_summary"]["lane_threads"], 8)
            self.assertEqual(res["service_summary"]["witness_cache_bytes"], 16 * (1 << 30))
            self.assertEqual(res["guard_summary"]["run_id"], "abcd1234ef56")

            w = res["full_request_window"]["breakdown"]["witness_wprod"]
            self.assertAlmostEqual(w["equal_split_ms"], 50.0, places=3)
            pr = res["prove_run_window"]["breakdown"]
            self.assertAlmostEqual(pr["commit_a"]["equal_split_ms"], 34.0, places=3)
            self.assertAlmostEqual(pr["commit_h"]["equal_split_ms"], 32.0, places=3)
            self.assertAlmostEqual(pr["domain_slots_14_18"]["equal_split_ms"], 106.0, places=3)
            self.assertAlmostEqual(pr["slot_19_tab"]["equal_split_ms"], 8.0, places=3)
            self.assertAlmostEqual(pr["other_prover_slots"]["equal_split_ms"], 10.0, places=3)
            self.assertAlmostEqual(pr["gathers_and_open_folds"]["equal_split_ms"], 12.0, places=3)
            md = mod.render_table(res)
            self.assertIn("1. Measured Per-Phase GPU Time", md)
            self.assertIn("3. Separate Labelled Scaling Step", md)

    def test_overlap_equal_split_conservation(self):
        recs = [
            {"gpu_start": 0.0, "gpu_end": 10.0, "lbl": "A"},
            {"gpu_start": 4.0, "gpu_end": 14.0, "lbl": "B"},
        ]
        sw = mod.sweep_window(recs, 0.0, 20.0, lambda r: r["lbl"])
        self.assertAlmostEqual(sw["gpu_busy_union_s"], 14.0, places=6)
        self.assertAlmostEqual(sw["breakdown"]["A"]["equal_split_ms"], 7000.0, places=3)
        self.assertAlmostEqual(sw["breakdown"]["B"]["equal_split_ms"], 7000.0, places=3)

    def test_endpoint_phase_precedes_generic_batch_tag(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "trace.tsv"
            p.write_text(make_synthetic_trace(blocks=2, include_endpoint_batch=True))
            res = mod.analyze(p, expected_blocks=2)
            self.assertEqual(res["prove_run_window"]["breakdown"]["domain_slots_14_18"]["buffers"], 10)
            self.assertAlmostEqual(res["prove_run_window"]["breakdown"]["domain_slots_14_18"]["equal_split_ms"], 106.0, places=3)
            self.assertIn("endpoint_in_c.commit_a_batch", res["prove_run_buckets"]["breakdown"])

    def test_refuses_incomplete_blocks_missing_end_dup_start_and_empty_trace(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            cases = [
                ("two_for_26", make_synthetic_trace(blocks=2), 26),
                ("missing_end", make_synthetic_trace(blocks=2, drop_last_block_end=True), 2),
                ("dup_start", make_synthetic_trace(blocks=2, dup_req_start=True), 2),
                ("empty_dev", make_synthetic_trace(blocks=2, empty_device=True), 2),
            ]
            for name, text, exp in cases:
                with self.subTest(case=name):
                    p = td / f"{name}.tsv"
                    p.write_text(text)
                    with self.assertRaises(ValueError):
                        mod.analyze(p, expected_blocks=exp)

    def test_refuses_untagged_buffers_by_default(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "bad.tsv"
            p.write_text(make_synthetic_trace(blocks=2, include_untagged=True))
            with self.assertRaises(ValueError):
                mod.analyze(p, expected_blocks=2)
            res = mod.analyze(p, expected_blocks=2, allow_untagged=True)
            self.assertEqual(res["untagged_buffers"], 1)

    def test_refuses_bad_resident_serve_logs(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            p = td / "trace.tsv"
            p.write_text(make_synthetic_trace(blocks=2))
            bad_logs = [
                ("wrong_profile", make_serve_log(blocks=2, profile="wrong-profile")),
                ("refused", make_serve_log(blocks=2, status="refused", accepted=0)),
                ("missing_nested_seg", make_serve_log(blocks=2, drop_nested_seg=True)),
                ("wrong_lanes", make_serve_log(blocks=2, lanes=6)),
                ("wrong_threads", make_serve_log(blocks=2, lane_threads=4)),
                ("zero_witness_cache", make_serve_log(blocks=2, witness_cache_bytes=0)),
            ]
            for name, text in bad_logs:
                with self.subTest(case=name):
                    s = td / f"{name}.log"
                    s.write_text(text)
                    with self.assertRaises(ValueError):
                        mod.analyze(p, serve_log_path=s, expected_blocks=2)

    def test_refuses_wrong_standalone_cli_and_failed_guard_and_checks_d65_env(self):
        with tempfile.TemporaryDirectory() as td:
            td = Path(td)
            p = td / "trace.tsv"
            p.write_text(make_synthetic_trace(blocks=2))
            c = td / "bad_cli.log"
            c.write_text("\n".join(make_inner_events(blocks=2, profile="wrong-profile", proved=False)) + "\n")
            with self.assertRaises(ValueError):
                mod.analyze(p, cli_log_path=c, expected_blocks=2)
            g = td / "bad_guard.json"
            g.write_text(make_guard(exit_code=1))
            with self.assertRaises(ValueError):
                mod.analyze(p, guard_json_path=g, expected_blocks=2)

            self.assertEqual(stg.DEPLOYMENT_CONTEXT, "zk60-classify-verdict")
            env = stg.resident_prover_env(
                td / "run", td / "trace/w16r2_3b", td / "models",
                base_env={"PATH": "/usr/bin", "HL_ROGUE": "99", "DYLD_FOO": "1", "A26_FIXED_X": "1"},
            )
            for absent in ("HL_ROGUE", "DYLD_FOO", "A26_FIXED_X"):
                self.assertNotIn(absent, env)
            for key, val in stg.W16R2_NATIVE_SETTINGS.items():
                self.assertEqual(env[key], val)


if __name__ == "__main__":
    unittest.main()

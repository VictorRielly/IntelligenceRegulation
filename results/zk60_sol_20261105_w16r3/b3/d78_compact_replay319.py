"""Complete source-derived replay for the fixed compact306 public fixture.

Prepared while native306 is unlaunched. No runtime qualification is implied by
this module. The enclosing guarded runner supplies authenticated public capture,
the exact independently rebuilt fixture, and an explicit B2 composition mode.
"""
import copy

from d78_capture_program159 import field
from d78_capture_envelope197 import read_regular
from d78_public_transcript186 import Batch, digest_bytes, require
from d78_public_pcs193 import Geometry, group_claims
from d78_claims207 import stage_claims
from d78_mask_functionals203 import derive_functionals
from d78_capture_chain234 import replay_observed_run
from d78_wire_binding215 import WirePlan, compare_stage_wire, MAX_SEGMENT
from d78_token_bindings198 import check_token_binding
from d78_endpoint_bindings213 import check_endpoint_bindings
from d78_token_descriptors227 import check_stage_definitions
from d78_token_polynomials217 import check_stage_polynomials as token_polynomials
from d78_token_model_tables220 import check_public_model_tables
from d78_token_hosts235 import derive_token_hosts
from d78_block_index239 import derive_block_index, check_block_index
from d78_block_descriptors243 import check_block_definitions
from d78_block_tables249 import derive_table_order, check_table_order
from d78_block_polynomials264 import check_stage_polynomials as block_polynomials
from d78_block_hosts232 import derive_block_hosts
from d78_schedule259 import check_schedule
from d78_fixture_identity292 import check_fixture_identity
from d78_compact_profile309 import BLOCK, PROFILE
from d78_compact_public310 import recipe_functions, check_public_values
from probe_public_model221 import public_fixture_words


def source_joint_claims(stages, *, block_geometry, block_metadata, token_geometry, token_metadata):
    """Project authenticated descriptors and concatenate producer then consumer.

    H sum claims come from the source index/geometry metadata, including split
    compact planes. No historical numeric plane-ID interval selects the signs.
    """
    require(len(stages) == 4 and set(block_metadata) == {1, 2} and set(token_metadata) == {0, 3}, "fixed compact claim stages")
    own = []
    for k, stage in enumerate(stages):
        if k in block_metadata:
            row_logs = {role: block_geometry["shape"]["log_cols"] for role in ("A", "H")}
            row_logs.update(Input=block_geometry["shape"]["endpoint_log_n"], Output=block_geometry["shape"]["endpoint_log_n"])
            hrole, metadata = "H", block_metadata[k]
        else:
            g = token_geometry[k]
            names = ("A-in", "H-in", "E-token-in", "B-in") if k == 0 else ("A-out", "H-out", "B-out", "E-token-out")
            row_logs = dict(zip(names, g["row_logs"]))
            hrole, metadata = names[1], token_metadata[k]
        claims = stage_claims(stage["arguments"], row_logs=row_logs)
        require(sum(len(rows) for rows in claims.values()) == metadata["private_descriptors"], "source claim terminal census")
        claims[hrole].append(copy.deepcopy(metadata["h_sum_claim"]))
        own.append(claims)
    return [
        {role: own[0][role] for role in ("A-in", "H-in", "E-token-in")},
        {"A": own[1]["A"], "H": own[1]["H"], "Input": own[0]["B-in"] + own[1]["Input"]},
        {"A": own[2]["A"], "H": own[2]["H"], "Input": own[1]["Output"] + own[2]["Input"]},
        {"A-out": own[3]["A-out"], "H-out": own[3]["H-out"], "B-out": own[2]["Output"] + own[3]["B-out"], "E-token-out": own[3]["E-token-out"]},
    ]


def replace_private_descriptors(stage, expected):
    require(len(stage["arguments"]) == len(expected), "source private replacement slot census")
    for argument, descriptors in zip(stage["arguments"], expected):
        cursor = iter(copy.deepcopy(descriptors))
        argument["tables"] = [next(cursor) if table["kind"] in ("private", "private_fanout") else table for table in argument["tables"]]
        require(next(cursor, None) is None, "source private replacement descriptor census")


def fact_geometry(facts):
    return Geometry(facts["log_n"], facts["inv_rate"], facts["checks"], facts["checks"], facts["rows"], "Coefficients")


def check_block_public(stage, arrays, fixture, *, equality_scaled):
    g, _, draws, points, families = derive_table_order(stage, BLOCK, base=fixture["base"], gate_shift=fixture["gate"], wrho_s=17, equality_scaled=equality_scaled)
    census = check_table_order(stage, families)
    functions = recipe_functions(g, draws, points, stage["logup_challenges"], fixture["activation"])
    cells = tables = 0
    for argument, rows in zip(stage["arguments"], families):
        recipes = [table for family in rows for table in family["tables"]]
        require(len(argument["tables"]) == len(recipes), "compact source public recipe census")
        for actual, recipe in zip(argument["tables"], recipes):
            if recipe["kind"] == "public":
                require(recipe["label"] in functions, "compact source public recipe coverage")
                values = arrays.public(actual)
                check_public_values(recipe["label"], values, functions[recipe["label"]])
                tables += 1
                cells += len(values)
    require(tables == census["public_tables"], "compact source public table census")
    return {"tables": tables, "cells": cells}


def verify_compact(envelope, primitive, fixture, *, mode, receipt_root, progress=None):
    require(mode in ("outer", "scaled"), "fixed compact composition mode")
    require(len(envelope.stages) == 4 and envelope.run["blocks"] == 2, "fixed compact run length")
    binding = check_fixture_identity(envelope.run, envelope.public_statement, primitive, fixture)
    base, gate, cal = fixture["base"], fixture["gate"], fixture["cal"]
    require(gate == 19 and envelope.run["shape"]["wrho_s"] == 17, "fixed compact calibration class")
    schedule = check_schedule(envelope, primitive, cal=cal, stage_cals=[cal, cal], gate=gate, stage_gates=[gate, gate], trusted_profile=PROFILE, trusted_block_profile=BLOCK)
    # Rebuild the header from independently derived values at counter zero.
    # Stage layout hashes remain capture annotations, not new absorbed messages.
    envelope.run["parameter_line"] = schedule["parameter_line"]
    envelope.run["schedule_digest"] = list(schedule["schedule_digest"])
    rule, tr, _ = check_token_binding(envelope.run, envelope.public_statement, primitive, trusted_profile=PROFILE, trusted_block_profile=BLOCK)
    require(tr.counter == 0, "compact source header starts at zero")
    index = derive_block_index(BLOCK, base=base, gate_shift=gate, wrho_s=17)
    check_block_index(envelope.run["plane_index"], index)
    envelope.run["plane_index"] = index
    check_endpoint_bindings(envelope.run, primitive, trusted_profile=PROFILE, trusted_block_profile=BLOCK)
    embedding, head, multipliers = public_fixture_words()
    token_model = check_public_model_tables(envelope, primitive, embedding=embedding, head=head, multipliers=multipliers)
    del embedding, head, multipliers

    block_g = schedule["base_geometry"]
    require([p["words"] for p in block_g["feature_pieces"]] == [65536, 32768, 16384], "fixed compact three-piece geometry")
    token_g, token_meta, block_meta = {}, {}, {}
    plans, functionals = [{} for _ in envelope.stages], [None for _ in envelope.stages]
    removed_graphs, public_cells, public_tables, source_expressions = 0, 0, 0, 0
    for k in (1, 2):
        stage = envelope.stages[k]
        for argument in stage["arguments"]:
            require(argument.pop("program", None) is not None, "compact captured graph removal")
            removed_graphs += 1
        g, _, descriptors, metadata = check_block_definitions(stage, BLOCK, base=base, gate_shift=gate, wrho_s=17)
        block_meta[k] = metadata
        replace_private_descriptors(stage, descriptors)
        public = check_block_public(stage, envelope.arrays, fixture, equality_scaled=mode == "scaled")
        public_cells += public["cells"]
        public_tables += public["tables"]
        layer_cal = schedule["stage_calibrations"][k - 1]
        norm = {name: layer_cal[name] for name in ("cn_a", "cn_m", "ceps")}
        polynomial = block_polynomials(stage, BLOCK, envelope.arrays, base=base, gate_shift=gate, wrho_s=17, norm=norm, activation=fixture["activation"], equality_scaled=mode == "scaled")
        source_expressions += len(polynomial["polynomials"])
        plans[k] = {
            "geometry": [(s["main"], s["ext"], s["degree"]) for s in g["physical_slots"]],
            "stage_geometry": (g["shape"]["log_cols"], g["a_rows"], g["h_rows"]),
            "batches": {at: Batch(tuple(s["members"]), s["main"], s["ext"], s["degree"]) for at, s in enumerate(g["physical_slots"]) if any(s["members"] == group["members"] for group in g["zero_groups"])},
            "hosts": derive_block_hosts(stage["arguments"], g),
            "draws": metadata["physical_draw_counts"],
            "roles": [
                ("A", Geometry(g["shape"]["log_cols"], g["shape"]["inv_rate"], g["shape"]["opened_cols"], g["shape"]["opened_cols"], g["a_rows"], "Coefficients"), digest_bytes(stage["a_root"])),
                ("H", Geometry(g["shape"]["log_cols"], g["shape"]["inv_rate"], g["shape"]["opened_cols"], g["shape"]["opened_cols"], g["h_rows"], "Coefficients"), digest_bytes(stage["h_root"])),
                ("Input", fact_geometry(envelope.run["token_boundaries"][k - 1]["facts"]), digest_bytes(envelope.stages[k - 1]["boundary_committed"]["root"])),
            ],
        }
        functionals[k] = derive_functionals(stage["arguments"], geometry=plans[k]["geometry"], kinds=[s["kind"] for s in g["physical_slots"]], hosts=plans[k]["hosts"], terminal_polynomials=polynomial["polynomials"])
        require(functionals[k] == stage["mask"]["functionals"], "compact source block M functionals")
    for k, kind in ((0, "IN"), (3, "OUT")):
        stage = envelope.stages[k]
        g, descriptors, metadata = check_stage_definitions(envelope, kind)
        token_g[k], token_meta[k] = g, metadata
        replace_private_descriptors(stage, descriptors)
        polynomial = token_polynomials(stage, envelope.run["token_io"], envelope.arrays)
        prefix = "-in" if kind == "IN" else "-out"
        roles = [("A" + prefix, Geometry(g["log_n"], g["inv_rate"], g["checks"], g["checks"], g["a_rows"], "Coefficients"), digest_bytes(stage["a_root"])),
                 ("H" + prefix, Geometry(g["log_n"], g["inv_rate"], g["checks"], g["checks"], g["h_rows"], "Coefficients"), digest_bytes(stage["h_root"]))]
        tp = envelope.run["token_io"]
        if kind == "IN":
            roles.append(("E-token-in", fact_geometry(tp["input_endpoint"]), digest_bytes(tp["input_root"])))
        else:
            roles.extend([("B-out", fact_geometry(tp["b_out"]), digest_bytes(envelope.stages[2]["boundary_committed"]["root"])),
                          ("E-token-out", fact_geometry(tp["output_endpoint"]), digest_bytes(tp["output_root"]))])
        plans[k] = {"geometry": [(s.main, s.extension, s.degree) for s in g["slots"]], "draws": [s.draws for s in g["slots"]], "batches": {},
                    "stage_geometry": (g["log_n"], g["a_rows"], g["h_rows"]), "roles": roles, "hosts": derive_token_hosts(stage["arguments"], g)}
        functionals[k] = derive_functionals(stage["arguments"], geometry=plans[k]["geometry"], kinds=[s.kind for s in g["slots"]], hosts=plans[k]["hosts"], terminal_polynomials=polynomial["polynomials"])
        require(functionals[k] == stage["mask"]["functionals"], "compact source token M functionals")

    claims = source_joint_claims(envelope.stages, block_geometry=block_g, block_metadata=block_meta, token_geometry=token_g, token_metadata=token_meta)
    claim_count = sum(len(rows) for stage in claims for rows in stage.values())
    expected_claims = sum(m["private_descriptors"] for m in [*block_meta.values(), *token_meta.values()]) + len(envelope.stages)
    require(claim_count == expected_claims == 507, "compact source full joint claim census")
    bytes_checked = 0
    for k, (stage, plan) in enumerate(zip(envelope.stages, plans)):
        plan["boundary_geometry"] = (block_g["shape"]["endpoint_rows"] + 1, block_g["shape"]["endpoint_log_n"])
        plan["embedding_draws"] = token_g[0]["domains"]["d"] if k == 0 else 0
        plan["logup_draws"] = 2 if k == 3 else 3
        plan["claims"] = claims[k]
        for opening in stage["roles"]:
            require(opening["claims"] == claims[k][opening["role"]], "compact source ordered opening claims")
        slots = tuple((s.main, s.extension, s.degree, s.terms) for s in token_g[k]["slots"]) if k in token_g else tuple((s["main"], s["ext"], s["degree"], s["terms"]) for s in block_g["physical_slots"])
        openings = []
        for name, geometry, _ in plan["roles"]:
            _, groups, _ = group_claims(claims[k][name], geometry)
            openings.append((name, geometry, len(groups)))
        wire = WirePlan(b"HLPTKIN1" if k == 0 else b"HLPTKOT1" if k == 3 else b"HLPRUNS1", 4, k, k < 3, slots, tuple(openings))
        raw = read_regular(receipt_root, f"segment_{k:03}.bin", MAX_SEGMENT)
        bytes_checked += compare_stage_wire(raw, stage, binding=tr.state, plan=wire, arrays=envelope.arrays)["bytes"]
    del raw
    initial = tr.clone()
    result = replay_observed_run(envelope, tr, keys=rule.keys, stage_plans=plans, stage_functionals=functionals, full_pcs=True, progress=progress)
    original_tag = envelope.stages[-1]["end_tag"]
    envelope.stages[-1]["end_tag"] = list(original_tag)
    envelope.stages[-1]["end_tag"][0] ^= 1
    try:
        replay_observed_run(envelope, initial, keys=rule.keys, stage_plans=plans, stage_functionals=functionals, full_pcs=False)
    except ValueError as error:
        require(str(error) == "stage end position tag", "compact late tag control failed elsewhere")
        require(initial.counter == 0 and initial.state.hex() == envelope.public_statement["binding"], "failed compact replay advanced caller transcript")
    else:
        raise ValueError("altered compact final position tag admitted")
    finally:
        envelope.stages[-1]["end_tag"] = original_tag
    require(removed_graphs == source_expressions == 2 * len(block_g["physical_slots"]), "compact source expression/graph census")
    return {
        **result, "status": "EXACT_PUBLIC_COMPACT_TOKEN_SOURCE_WIRE_FS_M_PCS_REPLAY_PASS",
        "composition_mode": mode, "fixture_model_binding": binding,
        "source_derived_schedule_digest": schedule["schedule_digest"].hex(),
        "source_numeric_counter": schedule["security_counter"],
        "serialized_bytes_bound": bytes_checked, "projected_claims": claim_count, "ordered_boundary_joins": 3,
        "captured_block_graphs_removed": removed_graphs, "source_block_public_tables": public_tables, "source_block_public_cells": public_cells,
        "source_block_private_descriptors": sum(m["private_descriptors"] for m in block_meta.values()),
        "source_token_private_descriptors": sum(m["private_descriptors"] for m in token_meta.values()),
        "source_token_model_fold_tables": token_model["model_fold_tables_checked"],
        "terminal_counter": tr.counter, "terminal_state": tr.state.hex(),
        "late_tag_control_refused_atomically": True,
        "pending": ["new test-profile S25/formal/privacy/production acceptance", "external checkpoint authorization and general native model admission", "nonlinear/joint-view rank and privacy", "actual trained8B export/calibration/quality/fulltoken8B and final freeze"],
        "scope": "Exact public synthetic306fixture only,under explicit313test metadata policy. Independently reconstructed public model/block preimages supply calibration/gate/activation before source schedule/index/descriptors/public tables/expressions. Both equality modes are explicit caller choices. Source-derived H sums handle compact pieces;no old numeric plane-ID sign rule. All captured block graphs are removed. Fresh207joint claims and203Mfunctionals feed continuous keyed234FS/193PCS/201M;215binds every serialized segment byte. Counter/state are produced by continuous replay,not initialized from capture checkpoints or old4815literal. One late final-tag refusal verifies caller transcript atomicity. Native BLAKE3worker remains the shared trusted primitive. No checkpoint authorization,privacy/formal/production acceptance or general compact-profile claim.",
    }

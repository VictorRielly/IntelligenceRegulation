"""Source recipes for isolated native W16 constructor observations.

Prerequisite points and the tested constructor's draws come from the native
fixture. Other draws are placeholders to reconstruct the surrounding schedule;
they are not evidence for other constructors or a complete FS transcript.
"""
from d78_block_geometry230 import derive_block_geometry, log
from d78_block_descriptors243 import logical_draw_counts
from d78_block_tables249 import derive_table_order
from d78_public_transcript186 import require
from d78_capture_program159 import field


def constructor_case(case, native):
    profile, base, gate, wrho = (case[k] for k in ("profile", "base", "gate", "wrho"))
    g = derive_block_geometry(profile, base=base, gate_shift=gate, wrho_s=wrho)
    counts = logical_draw_counts(g)
    draws = {s: [[1000 * (s + 1) + j + 2, 2000 * (s + 1) + j + 3]
                 for j in range(count)] for s, count in enumerate(counts)}
    lt, lh = log(g["shape"]["t_pad"]), log(g["shape"]["h_pad"])
    pts, member = native["points"], native["member"]
    draws[10], draws[13], draws[5] = pts["pa"], pts["pz"], pts["pq"]
    require(pts["pq"][:lt] == pts["pk"][:lt] == pts["pv"][:lt], "native Q/K/V shared token point")
    draws[6], draws[7] = pts["pk"][lt:], pts["pv"][lt:]
    draws[9] = pts["po"][lt:lt + lh] + pts["po"][:lt] + pts["po"][lt + lh:]
    draws[4], draws[8] = pts["pht"] + [pts["lam"]], pts["ps"]
    draws[member] = native["draws"]
    require(len(draws[member]) == counts[member], "native W16 constructor draw count")
    stage = {"arguments": []}
    batches = {tuple(group["members"]) for group in g["zero_groups"]}
    for at, plan in enumerate(g["physical_slots"]):
        members, main = plan["members"], plan["main"]
        batched = tuple(members) in batches
        stage["arguments"].append({"slot": at, "members": members, "main": main,
            "extension": plan["ext"], "degree": plan["degree"],
            "definition_challenges": [v for s in members for v in draws[s]],
            "families": [{"logical_slot": s, "definition_challenges": draws[s]} for s in members],
            "batch_weights": [[s + 2, s + 3] for s in members] if batched else [],
            "batch_point": [[j + 2, j + 3] for j in range(main)] if batched else [],
            "rho": [[j + 5, j + 7] for j in range(main + plan["ext"])]})
    g, index, draws, points, families = derive_table_order(stage, profile, base=base, gate_shift=gate, wrho_s=wrho)
    for rows in families:
        for row in rows:
            if row["logical_slot"] != member:
                continue
            # This fixture constructs logical definitions before B2 composition.
            recipe = []
            for table in row["tables"]:
                table = dict(table)
                if table["kind"] == "eq_scaled":
                    table["kind"] = "eq"
                    del table["scale"]
                if table["label"] == "zero" and table["kind"] == "eq":
                    n = g["logical_slots"][member]["main"]
                    values = draws[member]
                    tau = values[:n] if member in (17, 19) else values[-n:]
                    table["point"] = [list(v) for v in tau]
                recipe.append(table)
            points.update({k: field(native[k]) for k in ("alpha", "beta", "gamma", "g_exp", "g_act")})
            return g, index, draws, points, recipe
    raise ValueError("native W16 logical member missing")

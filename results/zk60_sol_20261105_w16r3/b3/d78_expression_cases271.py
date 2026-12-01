"""Public constructor-fixture adapters; these are not full token transcripts.

The F constructor supplies its own native draws and prerequisite G/U points.
Other logical draws are deterministic placeholders used only to reconstruct the
whole registered schedule around F. They do not qualify other constructors.
"""
from d78_block_geometry230 import derive_block_geometry, log
from d78_block_descriptors243 import logical_draw_counts
from d78_block_tables249 import derive_table_order
from d78_public_transcript186 import require

P = 0xffffffff00000001
MASK = (1 << 64) - 1


def public_inputs(case, trial, count):
    if trial in (0, 1):
        return [(trial, 0)] * count
    state = (0x9e3779b97f4a7c15 ^ (case << 32) ^ trial) & MASK
    def next_word():
        nonlocal state
        state ^= (state << 13) & MASK
        state ^= state >> 7
        state ^= (state << 17) & MASK
        return state % P
    return [(next_word(), next_word()) for _ in range(count)]


def f_case(case):
    profile, base, gate, wrho = (case[key] for key in ("profile", "base", "gate", "wrho"))
    native = case["f_case"]
    g = derive_block_geometry(profile, base=base, gate_shift=gate, wrho_s=wrho)
    counts = logical_draw_counts(g)
    draws = {s: [[1000 * (s + 1) + j + 2, 2000 * (s + 1) + j + 3]
                 for j in range(count)] for s, count in enumerate(counts)}
    lt = log(g["shape"]["t_pad"])
    draws[11], draws[12], draws[18] = native["pg"], native["pu"][lt:], native["draws"]
    require(native["pg"][:lt] == native["pu"][:lt], "native G/U shared token point")
    require(len(draws[18]) == counts[18], "native F constructor draw count")
    stage = {"arguments": []}
    batches = {tuple(group["members"]) for group in g["zero_groups"]}
    for at, plan in enumerate(g["physical_slots"]):
        members, main = plan["members"], plan["main"]
        batch = tuple(members) in batches
        stage["arguments"].append({"slot": at, "members": members, "main": main,
            "extension": plan["ext"], "degree": plan["degree"],
            "definition_challenges": [v for member in members for v in draws[member]],
            "families": [{"logical_slot": member, "definition_challenges": draws[member]} for member in members],
            "batch_weights": [[member + 2, member + 3] for member in members] if batch else [],
            "batch_point": [[j + 2, j + 3] for j in range(main)] if batch else [],
            "rho": [[j + 5, j + 7] for j in range(main + plan["ext"])]})
    g, index, draws, points, recipes = derive_table_order(stage, profile, base=base, gate_shift=gate, wrho_s=wrho)
    points.update({key: tuple(native[key]) for key in ("alpha", "beta", "gamma", "g_act")})
    g["aligned"] = {"product": {"shift": 16}}
    at = next(i for i, plan in enumerate(g["physical_slots"]) if plan["members"] == [18])
    require(len(recipes[at]) == 1, "F fixture family count")
    return g, index, draws, points, recipes[at][0]["tables"]

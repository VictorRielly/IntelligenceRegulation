"""Strict source descriptors for301's ordinary Layout::for_shape driver.

301never calls Layout::with_io_mask_rows. B::endpoint therefore uses the
ordinary pair at endpoint_rows-5 for both ends. Token-run stage layouts use
an incoming site at data+2,which remains the default in243/249/298. This
adapter explicitly selects boundary_io=False only for the fixed301driver.
No observed descriptor is edited and no mask-row comparison is skipped.
"""
import copy

from d78_block_geometry230 import derive_block_geometry
from d78_block_descriptors243 import logical_draw_counts
from d78_block_tables249 import derive_table_order
from d78_capture_program159 import field
from d78_public_transcript186 import require
from check_native_private298 import logical_recipe, private_tables, check_tables


def derive_case(case, scaled, *, boundary_io=False):
    require(type(boundary_io) is bool, "explicit admission IO layout mode")
    native = case["all_case"]
    profile, base, gate, wrho = (case[k] for k in ("profile", "base", "gate", "wrho"))
    g = derive_block_geometry(profile, base=base, gate_shift=gate, wrho_s=wrho)
    counts = logical_draw_counts(g)
    require([len(v) for v in native["draws"]] == counts, "all native constructor draw counts")
    require(len(native["physical"]) == len(g["physical_slots"]), "all native physical schedule count")
    stage = {"arguments": []}
    for at, (observed, plan) in enumerate(zip(native["physical"], g["physical_slots"])):
        members = plan["members"]
        require([observed[k] for k in ("members", "main", "extension", "degree")] == [members, plan["main"], plan["ext"], plan["degree"]], "all native physical geometry")
        stage["arguments"].append({"slot": at, "members": members, "main": plan["main"], "extension": plan["ext"], "degree": plan["degree"],
                                   "definition_challenges": [v for s in members for v in native["draws"][s]],
                                   "families": [{"logical_slot": s, "definition_challenges": native["draws"][s]} for s in members],
                                   "batch_weights": observed["weights"], "batch_point": observed["tau"],
                                   "rho": [[j + 5, j + 7] for j in range(plan["main"] + plan["ext"])]})
    g, index, draws, points, families = derive_table_order(stage, profile, base=base, gate_shift=gate, wrho_s=wrho, equality_scaled=scaled, boundary_io=boundary_io)
    points.update({k: field(native[k]) for k in ("alpha", "beta", "gamma", "g_exp", "g_act")})
    # As in283,this field is not an independently derived denominator.345
    # replaces the alignment with263's full actual activation-record result
    # before evaluating polynomials. Descriptor checks do not consume it.
    g["aligned"] = {"product": {"shift": 16}}
    return g, index, draws, points, families


def check_case(case, scaled):
    native = case["all_case"]
    require(native["scaled"] is scaled, "native descriptor B2 mode")
    g, _, _, _, families = derive_case(case, scaled, boundary_io=False)
    by_member = {row["logical_slot"]: row for rows in families for row in rows}
    counts = {"logical_parts": 0, "physical_parts": 0, "logical_fanouts": 0, "physical_fanouts": 0,
              "logical_fanout_parts": 0, "physical_fanout_parts": 0, "native_weight_values": 0}
    require(len(native["logical"]) == 23 and len(native["physical"]) == len(families), "native descriptor definition census")
    for member, observation in enumerate(native["logical"]):
        require(type(observation["member"]) is int and observation["member"] == member, "native descriptor logical order")
        found = check_tables(private_tables(observation["tables"]), logical_recipe(by_member[member]["tables"]), g["logical_slots"][member]["main"])
        for key, value in (("logical_parts", "parts"), ("logical_fanouts", "fanouts"), ("logical_fanout_parts", "fanout_parts"), ("native_weight_values", "weight_trials")):
            counts[key] += found[value]
    physical = []
    for at, (observation, rows) in enumerate(zip(native["physical"], families)):
        actual = private_tables(observation["tables"])
        expected = private_tables([table for row in rows for table in row["tables"]])
        found = check_tables(actual, expected, g["physical_slots"][at]["main"])
        require(found["parts"] == g["physical_slots"][at]["terms"], "native physical terminal census")
        physical.append(actual)
        for key, value in (("physical_parts", "parts"), ("physical_fanouts", "fanouts"), ("physical_fanout_parts", "fanout_parts"), ("native_weight_values", "weight_trials")):
            counts[key] += found[value]
    return g, families, physical, counts


def controls(case, scaled):
    """Accepted ordinary-layout case first;then targeted field/site mutations."""
    check_case(case, scaled)
    native = case["all_case"]
    at, tab = next((i, j) for i, row in enumerate(native["physical"]) for j, value in enumerate(row["tables"]) if value["kind"] == "private")
    changes = [("ordinary " + key, lambda c, key=key: c["all_case"]["physical"][at]["tables"][tab].__setitem__(key, c["all_case"]["physical"][at]["tables"][tab][key] + 1)) for key in ("claim", "terminal", "part", "local_main", "log_size", "mask_row", "extension_round")]
    changes.extend([
        ("ordinary role", lambda c: c["all_case"]["physical"][at]["tables"][tab].__setitem__("role", "H")),
        ("ordinary slice offset", lambda c: c["all_case"]["physical"][at]["tables"][tab]["slices"][0].__setitem__("offset", c["all_case"]["physical"][at]["tables"][tab]["slices"][0]["offset"] + 1)),
        ("ordinary coefficient", lambda c: c["all_case"]["physical"][at]["tables"][tab]["slices"][0]["coefficient"].__setitem__(0, 2)),
        ("ordinary coordinate", lambda c: c["all_case"]["physical"][at]["tables"][tab]["coordinates"].__setitem__(0, {"fixed": [0, 0]})),
        ("ordinary boolean claim", lambda c: c["all_case"]["physical"][at]["tables"][tab].__setitem__("claim", True)),
    ])
    logical = next(j for j, value in enumerate(native["logical"][21]["tables"]) if value["kind"] == "private" and value["role"] == "Input")
    physical, incoming = next((i, j) for i, row in enumerate(native["physical"]) for j, value in enumerate(row["tables"]) if value["kind"] == "private" and value["role"] == "Input")
    changes.extend([
        ("ordinary logical incoming changed to shared site", lambda c: c["all_case"]["logical"][21]["tables"][logical].__setitem__("mask_row", native["logical"][21]["tables"][logical]["mask_row"] + 2)),
        ("ordinary physical incoming changed to shared site", lambda c: c["all_case"]["physical"][physical]["tables"][incoming].__setitem__("mask_row", native["physical"][physical]["tables"][incoming]["mask_row"] + 2)),
    ])
    refused = []
    for name, change in changes:
        changed = copy.deepcopy(case)
        change(changed)
        try:
            check_case(changed, scaled)
        except ValueError as error:
            require(str(error) == "native private descriptor fields", "ordinary descriptor control failed elsewhere")
            refused.append({"control": name, "message": str(error)})
        else:
            raise ValueError("changed ordinary-layout descriptor admitted: " + name)
    return refused

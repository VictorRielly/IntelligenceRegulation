"""Strict D78 token schedule binding with native uniform-layer admission.

Stage layout digests are capture annotations, not separately absorbed native
transcript messages. Expected calibration/gate inputs still require model
provenance; the full run schedule and model calibration bind the native header.
"""
from d78_schedule256 import derive_schedule as render_schedule
from d78_public_transcript186 import require,digest_bytes
from d78_token_descriptors227 import exact_equal


def uniform_signature(g):
    """The four comparisons in TokenRunStatement::new, token_io/run.rs."""
    return {"a":g["a_plane_domains"],"h":g["h_plane_domains"],"ranges":g["range_families"],
        "slots":[(s["main"],s["ext"],s["degree"])for s in g["logical_slots"]]}


def derive_schedule(run,primitive,**parameters):
    expected=render_schedule(run,primitive,**parameters);base=uniform_signature(expected["base_geometry"])
    for g in expected["layer_geometry"]:
        require(uniform_signature(g)==base,"source-derived uniform D78 token block layout")
    return expected


def check_schedule(envelope,primitive,**parameters):
    expected=derive_schedule(envelope.run,primitive,**parameters);run=envelope.run
    for key in ("parameter_line","stage_lines"):
        require(exact_equal(run[key],expected[key]),"source-derived run "+key)
    require(exact_equal(run["layout_description"],expected["block_description"]),"source-derived block layout description")
    require(exact_equal(run["token_io"]["stage_in_layout"],expected["in_description"])and exact_equal(run["token_io"]["stage_out_layout"],expected["out_description"]),"source-derived token layout descriptions")
    require(run["stage_lines_coordinate_system"]=="logical-family-IDs","source-derived schedule coordinate system")
    require(digest_bytes(run["schedule_digest"])==expected["schedule_digest"],"source-derived full run schedule digest")
    require(len(envelope.stages)==len(expected["stage_layout_digests"]),"source-derived stage layout digest census")
    for stage,want in zip(envelope.stages,expected["stage_layout_digests"]):
        require(digest_bytes(stage["layout_digest"])==want,"source-derived stage layout digest")
    return expected

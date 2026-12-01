"""Exact JSON numeric grammar around the qualified210 statement derivation.

Python bool/int and float/int equality must not admit malformed endpoint facts.
The original210 component and its211/212 evidence remain unchanged.
"""
from d78_public_transcript186 import require
from d78_endpoint_bindings210 import check_endpoint_bindings as derive_bindings


def exact_numeric_tree(value):
    pending=[(value,0)];nodes=0
    while pending:
        item,depth=pending.pop();nodes+=1
        require(nodes<=4096 and depth<=16,"endpoint fact grammar limits")
        kind=type(item)
        require(kind in (dict,list,str,int),"endpoint facts require exact JSON integers")
        if kind is dict:
            require(all(type(k)is str for k in item),"endpoint fact key type")
            pending.extend((v,depth+1)for v in item.values())
        elif kind is list:pending.extend((v,depth+1)for v in item)


def check_endpoint_bindings(run,primitive,*,trusted_profile,trusted_block_profile):
    require(type(run)is dict,"token run object")
    tp=run["token_io"];sh=run["shape"]
    for key in ("input_endpoint","output_endpoint","b_in","b_out"):
        exact_numeric_tree(tp[key])
    exact_numeric_tree(run["token_boundaries"])
    for value in (run["blocks"],run["boundaries"],tp["s_in"],tp["s_out"],tp["input_endpoint_opened_at_stage"],
                  tp["output_endpoint_opened_at_stage"],sh["endpoint_log_n"],sh["endpoint_inv_rate"],sh["opened_cols"]):
        require(type(value)is int,"exact endpoint/boundary scalar integer")
    result=derive_bindings(run,primitive,trusted_profile=trusted_profile,trusted_block_profile=trusted_block_profile)
    return {**result,"exact_nested_json_integer_types":True}

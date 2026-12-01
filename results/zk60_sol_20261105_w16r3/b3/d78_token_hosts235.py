"""Source-derived token host lists, selected independently of observed lists."""
from d78_capture_program159 import field
from d78_public_transcript186 import require
from d78_token_descriptors227 import exact_equal


def derive_token_hosts(arguments,g):
    require(len(arguments)==len(g["slots"]),"token host schedule census")
    result=[[]for _ in arguments]
    if g["kind"]=="OUT":
        for at,prior,nu_at in ((2,1,5),(6,4,g["slots"][6].main+(g["slots"][6].h_sites+2))):
            draws=[field(v)for v in arguments[at]["definition_challenges"]]
            require(len(draws)==g["slots"][at].draws,"source token host definition draw count")
            nu=draws[nu_at];require(nu!=(0,0),"source token host nonzero coefficient")
            result[at]=[{"slot":prior,"coefficient":list(nu)}]
    for argument,expected in zip(arguments,result):require(exact_equal(argument["hosted"],expected),"source-derived token host list")
    return result

"""Reconstruct ordered CFS M functionals from caller-authenticated slots.

The enclosing checker owns slot definitions, geometry, host coefficients and
terminal polynomial values. This component does not authenticate those inputs.
"""
from d78_capture_program159 import P,ZERO,ONE,field,mul
from d78_public_transcript186 import require,sub
from d78_public_mask201 import sum_weights,eval_weights


def inverse(value):
    a,b=field(value)
    norm=(a*a-7*b*b)%P
    require(norm!=0,"noninvertible CFS challenge")
    inv=pow(norm,P-2,P)
    return (a*inv%P,-b*inv%P)


def derive_functionals(arguments,*,geometry,kinds,hosts,terminal_polynomials):
    """Return the exact native [standalone Gamma, eval]* then host Gamma list.

    All four keyword inputs must be selected by the enclosing definition gate,
    independently of an M opening's reported functionals.
    """
    count=len(geometry)
    require(len(arguments)==len(kinds)==len(hosts)==len(terminal_polynomials)==count,"M slot schedule census")
    specs=tuple((n+e,d)for n,e,d in geometry)
    regular=[];deferred=[];challenges=[]
    for s,(argument,(main,ext,degree),kind,hosted,polynomial)in enumerate(zip(arguments,geometry,kinds,hosts,terminal_polynomials)):
        require(argument["slot"]==s and type(argument["slot"])is int,"M physical slot order")
        require(tuple(argument[k]for k in ("main","extension","degree"))==(main,ext,degree),"M slot geometry")
        require(argument["kind"]==kind and kind in ("Standalone","Host","Private"),"M slot kind")
        require(argument["hosted"]==hosted,"M authenticated host coefficients")
        rho=[field(v)for v in argument["rho"]]
        require(len(rho)==main+ext and all(e not in (ZERO,ONE)for e in rho[main:]),"M nondegenerate extension points")
        c=field(argument["c"])
        require(c!=ZERO,"M nonzero CFS challenge")
        g=mul(sub(field(argument["sumcheck_final"]),field(polynomial)),inverse(c))
        require(g==field(argument["mask_eval"]),"M independently derived mask evaluation")
        def term(at,scale):
            return {"slot":at,"weights":[list(mul(w,scale))for w in sum_weights(specs[at])]}
        if kind=="Standalone":
            require(not hosted,"standalone slot has hosts")
            regular.append({"terms":[term(s,c)],"value":list(field(argument["scalar"]))})
        elif kind=="Host":
            require(bool(hosted),"host slot has no prerequisites")
            terms=[term(s,c)]
            for host in hosted:
                at=host["slot"]
                require(type(at)is int and 0<=at<s and kinds[at]=="Private","M prerequisite order/kind")
                terms.append(term(at,mul(sub(ZERO,field(host["coefficient"])),challenges[at])))
            deferred.append({"terms":terms,"value":list(field(argument["scalar"]))})
        else:require(not hosted,"private slot has hosts")
        regular.append({"terms":[{"slot":s,"weights":[list(w)for w in eval_weights(rho,degree)]}],"value":list(g)})
        challenges.append(c)
    return regular+deferred

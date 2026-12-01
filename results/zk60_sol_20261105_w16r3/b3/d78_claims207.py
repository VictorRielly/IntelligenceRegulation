"""Independent masked-terminal to PCS-claim projection and ordered joins.

The caller must authenticate all private descriptors and the role row widths.
Neither a self-reported descriptor nor a successful projection is admission.
"""
from d78_capture_program159 import ZERO,ONE,field,mul,complement,product
from d78_public_transcript186 import require


def build_claim(descriptor,rho,extensions,value,*,row_log):
    require(type(row_log)is int and 0<=row_log<=20,"claim row width")
    n=1<<row_log;log=descriptor["log_size"]
    require(type(log)is int and 0<=log<=32,"claim slice dimension")
    require(type(descriptor["coordinates"])is list and len(descriptor["coordinates"])==log,"claim coordinate count")
    point=[]
    for coordinate in descriptor["coordinates"]:
        require(type(coordinate)is dict and len(coordinate)==1,"claim coordinate grammar")
        if "fixed"in coordinate:value_at=field(coordinate["fixed"])
        else:
            key="rho"if "rho"in coordinate else "flip"
            require(key in coordinate,"claim coordinate kind")
            at=coordinate[key]
            require(type(at)is int and 0<=at<len(rho),"claim coordinate index")
            value_at=field(rho[at])
            if key=="flip":value_at=complement(value_at)
        point.append(list(value_at))
    es=[field(e)for e in extensions]
    require(es and all(e not in (ZERO,ONE)for e in es),"claim terminal mask degeneracy")
    at=descriptor["extension_round"]
    require(type(at)is int and 0<=at<len(es),"claim extension round")
    cd=product(complement(e)for e in es)
    cm=product((complement(e)for e in es[at+1:]),es[at])
    slices=descriptor["slices"]
    require(type(slices)is list and 1<=len(slices)<=65536,"claim data slices")
    parts=[]
    for item in slices:
        require(type(item)is dict and set(item)=={"offset","coefficient"},"claim data slice grammar")
        offset=item["offset"]
        require(type(offset)is int and offset>=0,"claim data offset")
        parts.append({"offset":offset,"log_size":log,"coefficient":list(mul(field(item["coefficient"]),cd)),"point":point})
    logm=min(log,row_log)
    c0=slices[0]["offset"]%n if log<row_log else 0
    require(c0+(1<<logm)<=n,"claim mask subrow crosses row")
    mask=descriptor["mask_row"]
    require(type(mask)is int and mask>=0,"claim mask row")
    tail=point[log-logm:]
    for k,u in enumerate((ONE,(0,1))):
        parts.append({"offset":(mask+k)*n+c0,"log_size":logm,"coefficient":list(mul(cm,u)),"point":tail})
    return {"parts":parts,"value":list(field(value))}


def stage_claims(arguments,*,row_logs):
    claims={role:[]for role in row_logs}
    for s,arg in enumerate(arguments):
        require(arg["slot"]==s,"claim slot order")
        main=arg["main"];rho=[field(v)for v in arg["rho"]]
        require(len(rho)==main+arg["extension"],"claim slot point")
        used=set();cursor=0
        for table in arg["tables"]:
            parts=table["parts"]if table["kind"]=="private_fanout"else [table]if table["kind"]=="private"else []
            for descriptor in parts:
                terminal=descriptor.get("terminal",cursor);cursor+=1
                require(type(terminal)is int and 0<=terminal<len(arg["terminals"])and terminal not in used,"claim terminal consumption")
                used.add(terminal)
                role=descriptor["role"]
                require(role in claims,"claim declared role")
                index=descriptor["claim"]
                require(type(index)is int and index==len(claims[role]),"claim role index/order")
                claims[role].append(build_claim(descriptor,rho[:main],rho[main:],arg["terminals"][terminal],row_log=row_logs[role]))
        require(used==set(range(len(arg["terminals"]))),"unconsumed claim terminal")
    return claims


def sum_claim(planes):
    """Caller-authenticated (real offset, imaginary offset, log, sign) tuples."""
    parts=[]
    for real,imag,log,sign in planes:
        require(all(type(x)is int and x>=0 for x in (real,imag,log))and sign in (1,-1),"sum claim plane")
        for offset,unit in ((real,ONE),(imag,(0,1))):
            parts.append({"offset":offset,"log_size":log,"coefficient":list(mul((sign%0xffffffff00000001,0),unit)),"point":[]})
    return {"parts":parts,"value":[0,0]}

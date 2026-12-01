"""Independent IN/OUT terminal expressions and deterministic public tables.

Two public model folds (embedding lookup and classifier head) still need the
enclosing model-table provenance check. Private descriptors and whole profile
geometry are also enclosing-gate obligations. No native verifier is invoked.
"""
from d78_capture_program159 import P,ZERO,ONE,field,add,mul,complement,product,eq_point,mle
from d78_public_transcript186 import require,sub


def k(n):return (n%P,0)


def total(values):
    result=ZERO
    for value in values:result=add(result,value)
    return result


def weighted(coefficients,values):return total(mul(a,b)for a,b in zip(coefficients,values))


def bytes_value(values):return total(mul(k(1<<(8*i)),v)for i,v in enumerate(values))


def helper_relations(queries,helpers,alpha,coefficients):
    require(len(helpers)==len(coefficients)==(len(queries)+1)//2,"token helper count")
    terms=[]
    for i,h in enumerate(helpers):
        a=sub(alpha,queries[2*i])
        if 2*i+1<len(queries):
            b=sub(alpha,queries[2*i+1]);relation=sub(mul(mul(h,a),b),add(a,b))
        else:relation=sub(mul(h,a),ONE)
        terms.append(mul(coefficients[i],relation))
    return total(terms)


def fold(values,zeta):
    result=ZERO;power=ONE
    for value in values:result=add(result,mul(power,value));power=mul(power,zeta)
    return result


def terminal_values(argument,arrays):
    main=argument["main"];rho=[field(v)for v in argument["rho"]]
    require(len(rho)==main+argument["extension"],"token terminal point arity")
    require(all(e not in (ZERO,ONE)for e in rho[main:]),"token terminal mask degeneracy")
    selector=product(complement(e)for e in rho[main:]);values=[];private=0
    for table in argument["tables"]:
        kind=table["kind"]
        if kind=="eq":
            require(type(table["start"])is int and table["start"]==0,"token equality start")
            point=[field(v)for v in table["point"]]
            require(len(point)<=main,"token equality dimension")
            value=mul(selector,eq_point(point,rho[:len(point)]))
        elif kind=="public":
            require(all(key in table for key in ("len","sha256","values")),"token public table grammar")
            value=mul(selector,mle(arrays.public(table),rho[:main]))
        else:
            require(kind=="private" and private<len(argument["terminals"]),"token private terminal order")
            value=field(argument["terminals"][private]);private+=1
        values.append(value)
    require(private==len(argument["terminals"]),"token terminal consumption")
    return values


def check_stage_polynomials(stage,tp,arrays):
    kind=stage["stage_kind"];args=stage["arguments"]
    require(kind in ("IN","OUT")and len(args)==(4 if kind=="IN"else 11),"token stage slot census")
    logup=[field(v)for v in stage["logup_challenges"]]
    if kind=="IN":
        require(len(logup)==3,"IN LogUp challenge count")
        beta,gamma,alpha=logup;g=mul(k(135),gamma)
    else:
        require(len(logup)==2,"OUT LogUp challenge count")
        gamma,alpha=logup;g=mul(k(133),gamma)
    l=tp["limbs"];norm=tp["final_norm"]
    require(type(l)is int and 1<=l<=8,"token keyed byte count")
    all_values=[];polynomials=[];derived_tables=conditional_tables=0
    for s,arg in enumerate(args):
        require(arg["slot"]==s,"token slot order")
        v=terminal_values(arg,arrays);all_values.append(v)
        draws=[field(x)for x in arg["definition_challenges"]]
        n=arg["main"]
        def table_shape(want):require([t["kind"]for t in arg["tables"]]==want,"native token table order")
        def public(index,fn):
            nonlocal derived_tables
            table=arg["tables"][index];values=arrays.public(table)
            require(len(values)==1<<n,"native token public cube")
            require(all(field(value)==fn(i)for i,value in enumerate(values)),"derived token public table")
            derived_tables+=1
        def support(index,length):public(index,lambda i:ONE if i<length else ZERO)
        def eq(index,point):
            require(arg["tables"][index]["point"]==[list(p)for p in point],"derived token equality point")
        def challenges(tau,mu,extra):
            require(len(draws)==tau+mu+extra,"native token definition draw count")
            require(all(x!=ZERO for x in draws[tau:]),"native token nonzero definition challenge")
            return draws[tau:tau+mu],draws[tau+mu:]
        hosted=[]
        if kind=="IN":
            if s==0:
                table_shape(["eq","public","private","private"]);eq(0,draws);support(1,tp["T"])
                result=mul(v[0],sub(v[3],mul(v[1],v[2])))
            elif s==1:
                table_shape(["eq","public","public","private","private","private"])
                mu,extra=challenges(n,3,1);zeta=extra[0];eq(0,draws[:n]);support(1,tp["T"]);support(2,1)
                q=add(add(v[3],mul(beta,v[5])),g)
                rel=sub(mul(v[4],sub(alpha,q)),v[1]);bos=mul(v[2],sub(v[3],k(tp["bos"])))
                pad=mul(complement(v[1]),add(v[3],mul(zeta,v[4])))
                result=mul(v[0],weighted(mu,[rel,bos,pad]))
            elif s==2:
                table_shape(["eq","public","public","private","private"])
                mu,extra=challenges(n,2,1);zeta=extra[0];eq(0,draws[:n]);support(1,tp["V"])
                # The folded embedding table needs authenticated model rows.
                conditional_tables+=1
                rel=sub(mul(v[4],sub(alpha,v[2])),v[3]);pad=mul(complement(v[1]),add(v[3],mul(zeta,v[4])))
                result=mul(v[0],weighted(mu,[rel,pad]))
            else:
                table_shape(["public","private"]);require(not draws,"ZS draws no challenges");public(0,lambda _:ONE)
                result=mul(v[0],v[1])
        elif s==0:
            table_shape(["eq","private","private"]);eq(0,draws);result=mul(v[0],sub(v[1],v[2]))
        elif s==1:
            table_shape(["public","private"]);require(not draws,"SS draws no challenges");support(0,tp["d"])
            result=mul(mul(v[0],v[1]),v[1])
        elif s==2:
            table_shape(["eq","public"]+["private"]*11)
            mu,extra=challenges(1,4,2);nu,zeta=extra;eq(0,draws[:1]);support(1,1)
            d,dsq=v[2:4];dl,a1,a2=(bytes_value(v[o:o+3])for o in (4,7,10))
            pad=mul(complement(v[1]),add(d,mul(zeta,dsq)))
            zc=weighted(mu,[sub(dsq,mul(d,d)),sub(d,dl),sub(sub(add(d,d),a1),a2),pad])
            result=add(mul(v[0],zc),mul(mul(nu,v[1]),sub(add(dsq,a1),k(norm["ceps"]))))
            hosted=[{"slot":1,"coefficient":list(nu)}]
        elif s==3:
            table_shape(["eq","public","private","private"])
            mu,_=challenges(n,2,0);eq(0,draws[:n]);public(1,lambda i:ONE if i%2==0 and i//2<9 else ZERO)
            helper=helper_relations([add(v[2],g)],[v[3]],alpha,[ONE]);pad=mul(complement(v[1]),v[2])
            result=mul(v[0],weighted(mu,[helper,pad]))
        elif s==4:
            table_shape(["private","public"])
            require(len(draws)==max(12,(tp["V_pad"]-1).bit_length()),"head vocabulary point")
            conditional_tables+=1;result=mul(v[0],v[1])
        elif s==5:
            table_shape(["eq","public"]+["private"]*19)
            mu,extra=challenges(n,10,1);zeta=extra[0];eq(0,draws[:n]);support(1,tp["d"])
            x,xl0,xl1,y=v[2:6];rh=bytes_value(v[6:10]);sg=bytes_value(v[10:14]);d=v[14]
            kd=mul(d,k(1<<(norm["tn"]+1)))
            c0=sub(sub(add(mul(x,k(2*norm["g0"]*norm["cn"])),mul(d,k(1<<norm["tn"]))),mul(kd,y)),rh)
            c1=sub(add(add(sg,rh),ONE),kd);c2=sub(sub(add(x,k(32768)),xl0),mul(k(256),xl1))
            queries=[add(q,g)for q in [xl0,xl1,add(y,k(127)),sub(k(127),y),*v[6:10],*v[10:14]]]
            helper=helper_relations(queries,v[15:21],alpha,mu[3:9]);pad=mul(complement(v[1]),fold(v[2:14],zeta))
            result=mul(v[0],add(add(mul(v[1],weighted(mu[:3],[c0,c1,c2])),helper),mul(mu[9],pad)))
        elif s==6:
            helpers=(l+1)//2;table_shape(["eq","eq","public","public"]+["private"]*(l+3+helpers))
            mu,extra=challenges(n,helpers+2,2);nu,zeta=extra;eq(0,draws[:n]);eq(1,[field(x)for x in args[4]["definition_challenges"]])
            support(2,tp["V"]);public(3,lambda i:k(i))
            e=v[4];limbs=v[5:5+l];tok,m=v[5+l:7+l];delta=bytes_value(limbs)
            inv_v=k(pow(tp["V_pad"],P-2,P));lstar=mul(v[2],add(m,mul(inv_v,sub(sub(v[3],tok),delta))))
            helper=helper_relations([add(q,g)for q in limbs],v[7+l:],alpha,mu[1:1+helpers])
            pad=mul(complement(v[2]),fold([e,*limbs],zeta))
            zc=add(add(mul(mu[0],mul(e,complement(e))),helper),mul(mu[-1],pad))
            result=add(mul(v[0],zc),mul(mul(nu,v[1]),lstar));hosted=[{"slot":4,"coefficient":list(nu)}]
        elif s==7:
            table_shape(["public"]*3+["private"]*(l+2));challenges(0,3,0)
            support(0,tp["V"]);public(1,lambda i:k(i));support(2,1)
            e=v[3];delta=bytes_value(v[4:4+l]);tok=v[4+l];c0,c1,c2=draws
            result=sub(mul(mul(v[0],e),add(add(c0,mul(c1,v[1])),mul(c2,delta))),mul(v[2],add(c0,mul(c1,tok))))
        elif s==8:
            table_shape(["eq","public","public","private","private"])
            mu,extra=challenges(n,2,1);zeta=extra[0];eq(0,draws[:n]);support(1,256);public(2,lambda i:add(k(i%256),g))
            rel=sub(mul(v[4],sub(alpha,v[2])),v[3]);pad=mul(complement(v[1]),add(v[3],mul(zeta,v[4])))
            result=mul(v[0],weighted(mu,[rel,pad]))
        elif s==9:
            table_shape(["public","private"]);require(not draws,"ZS draws no challenges");public(0,lambda _:ONE)
            result=mul(v[0],v[1])
        else:
            table_shape(["eq","public","private","private"]);eq(0,draws);support(1,1)
            result=mul(v[0],sub(v[3],mul(v[1],v[2])))
        require(arg["hosted"]==hosted,"derived token hosted coefficient")
        require(result==field(arg["terminal_polynomial"]),"independent native token terminal expression")
        require(add(result,mul(field(arg["c"]),field(arg["mask_eval"])))==field(arg["sumcheck_final"]),"token masked terminal equation")
        polynomials.append(result)
    return {"polynomials":polynomials,"deterministic_public_tables_derived":derived_tables,
            "model_fold_tables_pending_provenance":conditional_tables,"proof_or_privacy_acceptance":False}

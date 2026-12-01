"""Independent public D78 Fiat-Shamir and sumcheck replay components.

Only BLAKE3 is delegated to a standard primitive. This module never invokes
the native verifier. A caller must independently authenticate the profile,
schedule, public tables and PCS/M statements; replay alone is not a gate.
"""
from dataclasses import dataclass
import struct

from d78_capture_program159 import P, ZERO, ONE, add, mul, field

CONTEXTS = {
    "transcript":"hashline-zk-mr1 2026-09-20 fiat-shamir transcript",
    "column":"hashline-zk-mr1 2026-09-20 pcs column digest",
    "leaf":"hashline-zk-mr1 2026-09-20 pcs salted merkle leaf",
    "node":"hashline-zk-mr1 2026-09-20 pcs merkle inner node",
}
HOSTS = {14:(10,13),15:(5,9),17:(4,8)}


class InvalidReplay(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidReplay(message)


def word(value):
    require(type(value) is int and 0 <= value < 1 << 64,"u64 word")
    return struct.pack("<Q",value)


def digest_bytes(value):
    require(type(value) is list and len(value)==32 and all(type(x) is int and 0 <= x <= 255 for x in value),"digest bytes")
    return bytes(value)


def fp2_bytes(values):
    return b"".join(struct.pack("<QQ",*field(value)) for value in values)


def sub(a,b):
    return ((a[0]-b[0])%P,(a[1]-b[1])%P)


class HashRule:
    def __init__(self, primitive, trusted_profile):
        require(type(trusted_profile) is str and trusted_profile,"trusted profile")
        self.primitive,self.profile=primitive,trusted_profile
        self.keys={name:primitive.hash(trusted_profile.encode(),context=context) for name,context in CONTEXTS.items()}

    def check_capture(self, observed):
        require(type(observed) is dict and set(observed)=={"rule","profile","contexts","keys_hex"},"hash rule grammar")
        require(observed["rule"]=="blake3-keyed/1" and observed["profile"]==self.profile,"trusted hash profile/rule")
        require(observed["contexts"]==CONTEXTS,"hash contexts")
        require(observed["keys_hex"]=={k:v.hex() for k,v in self.keys.items()},"derived public hash keys")


class Transcript:
    def __init__(self, primitive, domain, *, key=None):
        require(type(domain) is bytes,"transcript domain")
        require(key is None or type(key) is bytes and len(key)==32,"transcript key")
        self.primitive,self.key=primitive,key
        self.state=primitive.hash(b"hashline-v1/"+domain,key=key)
        self.counter=0

    def clone(self):
        twin=object.__new__(Transcript)
        twin.primitive,twin.key,twin.state,twin.counter=self.primitive,self.key,self.state,self.counter
        return twin

    def replace(self,twin):
        require(twin.primitive is self.primitive and twin.key==self.key,"transcript mode changed")
        self.state,self.counter=twin.state,twin.counter

    def absorb(self,label,data):
        require(type(label) is bytes and isinstance(data,(bytes,bytearray,memoryview)),"transcript bytes")
        prefix=self.state+word(len(label))+label+word(len(data))
        self.state=self.primitive.hash_chunks([prefix,data],len(prefix)+len(data),key=self.key)

    def absorb_u64(self,label,value):
        self.absorb(label,word(value))

    def absorb_fp2(self,label,values):
        self.absorb(label,fp2_bytes(values))

    def squeeze(self):
        out=self.primitive.hash(self.state+b"squeeze"+word(self.counter),key=self.key)
        self.counter+=1
        self.state=out
        return out

    def challenge_fp(self):
        return int.from_bytes(self.squeeze()[:16],"little")%P

    def challenge_fp2(self):
        raw=self.squeeze()
        return (int.from_bytes(raw[:16],"little")%P,int.from_bytes(raw[16:],"little")%P)

    def challenges(self,count):
        require(type(count) is int and 0 <= count <= 4096,"challenge vector limit")
        return [self.challenge_fp2() for _ in range(count)]

    def challenge_indices(self,count,bound):
        require(type(count) is int and 0 <= count <= 65536,"index count")
        require(type(bound) is int and 0 < bound <= 1 << 32 and bound & (bound-1)==0,"index bound")
        indices=[]
        while len(indices)<count:
            raw=self.squeeze()
            for (value,) in struct.iter_unpack("<Q",raw):
                if len(indices)==count:
                    break
                indices.append(value & (bound-1))
        return indices

    def checkpoint(self):
        return {"state":list(self.state),"next":list(self.clone().challenge_fp2())}

    def check(self,observed):
        require(type(observed) is dict and set(observed)=={"state","next"},"checkpoint grammar")
        require(digest_bytes(observed["state"])==self.state,"transcript checkpoint state")
        require(field(observed["next"])==self.clone().challenge_fp2(),"transcript checkpoint next challenge")


def interpolate(values,point):
    values=[field(v) for v in values]
    point=field(point)
    require(1 <= len(values) <= 6,"sumcheck polynomial degree")
    result=ZERO
    for i,value in enumerate(values):
        numerator,denominator=ONE,1
        for j in range(len(values)):
            if j!=i:
                numerator=mul(numerator,sub(point,(j,0)))
                denominator=denominator*(i-j)%P
        weight=mul(numerator,(pow(denominator,P-2,P),0))
        result=add(result,mul(value,weight))
    return result


def verify_sumcheck(transcript,claimed,degree,nvars,rounds):
    require(type(degree) is int and 1 <= degree <= 5,"sumcheck degree")
    require(type(nvars) is int and 0 <= nvars <= 64 and len(rounds)==nvars,"sumcheck round count")
    claim=field(claimed)
    rho=[]
    for messages in rounds:
        require(type(messages) is list and len(messages)==degree+1,"sumcheck round length")
        values=[field(v) for v in messages]
        require(add(values[0],values[1])==claim,"sumcheck s0+s1")
        transcript.absorb_fp2(b"sc-round",values)
        point=transcript.challenge_fp2()
        rho.append(point)
        claim=interpolate(values,point)
    return claim,rho


@dataclass(frozen=True)
class Batch:
    members:tuple
    main:int
    extension:int
    degree:int

    def descriptor(self):
        require(type(self.members) is tuple and 1 <= len(self.members) <= 23,"batch members")
        require(all(type(s) is int and 0 <= s < 23 for s in self.members) and tuple(sorted(set(self.members)))==self.members,"batch member order")
        require(type(self.main) is int and 0 <= self.main <= 64 and type(self.extension) is int and self.extension==1,"batch geometry")
        require(type(self.degree) is int and 1 <= self.degree <= 5,"batch degree")
        words=[1,self.main,self.extension,self.degree,len(self.members)]
        for member in self.members:
            hosts=HOSTS.get(member,())
            words.extend([member,self.main,*range(self.main),len(hosts),*hosts])
        return b"".join(word(v) for v in words)


def replay_definition(transcript,observation,*,batch):
    """Atomic replay with a caller-selected, authenticated physical batch."""
    twin=transcript.clone()
    twin.check(observation["before_definition"])
    weights=[field(v) for v in observation["batch_weights"]]
    point=[field(v) for v in observation["batch_point"]]
    if batch is None:
        require(not weights and not point,"ordinary slot has batch challenges")
    else:
        twin.absorb(b"pb-b2-batch",batch.descriptor())
        require(twin.challenges(len(batch.members))==weights,"batch weights")
        require(twin.challenges(batch.main)==point,"batch point")
    draws=[field(v) for v in observation["definition_challenges"]]
    require(twin.challenges(len(draws))==draws,"definition challenges")
    twin.check(observation["before"])
    transcript.replace(twin)


def replay_slot(transcript,observation,*,slot,batch,geometry,hosts,prior_scalars):
    """Replay one slot using the schedule and prerequisite coefficients supplied
    by an independent definition check; observations cannot choose either.
    """
    require(type(slot) is int and type(observation["slot"]) is int and observation["slot"]==slot,"physical slot")
    main,extension,degree=geometry
    require(all(type(observation[k]) is int for k in ("main","extension","degree")) and tuple(observation[k] for k in ("main","extension","degree"))==geometry,"physical slot geometry")
    twin=transcript.clone()
    replay_definition(twin,observation,batch=batch)
    twin.absorb_u64(b"pb-slot",slot)
    c=twin.challenge_fp2()
    require(c==field(observation["c"]) and c!=ZERO,"CFS challenge")
    scalar=field(observation["scalar"])
    twin.absorb_fp2(b"pb-scalar",[scalar])
    require(observation["hosted"]==hosts,"independent prerequisite coefficients")
    claim=scalar
    for host in hosts:
        at=host["slot"]
        require(type(at) is int and 0 <= at < slot and at < len(prior_scalars),"prerequisite order")
        claim=add(claim,mul(field(host["coefficient"]),field(prior_scalars[at])))
    require(claim==field(observation["claimed_sum"]),"hosted sum claim")
    final,rho=verify_sumcheck(twin,claim,degree,main+extension,observation["rounds"])
    require(rho==[field(v) for v in observation["rho"]],"sumcheck challenges")
    require(final==field(observation["sumcheck_final"]),"sumcheck final")
    twin.absorb_fp2(b"pb-term",observation["terminals"])
    twin.check(observation["after"])
    transcript.replace(twin)
    return final,rho

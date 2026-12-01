"""Bounded independent wire decoding matched to public capture observations.

Every loop bound and read width comes from a caller-selected WirePlan. This
checks byte provenance, not proof equations; use with the independent FS/PCS/M
components. No private owner state, prover arrays or native verifier is used.
"""
from dataclasses import dataclass
import struct

from d78_capture_program159 import P,field
from d78_public_transcript186 import require,digest_bytes
from d78_public_pcs193 import Geometry,vector_values

MAX_SEGMENT=64*1024*1024


@dataclass(frozen=True)
class WirePlan:
    magic:bytes
    total:int
    index:int
    boundary:bool
    slots:tuple  # (main, extension, degree, terminal count)
    openings:tuple  # (role name, Geometry, group count), in wire order

    @property
    def mask_rows(self):return 2*len(self.slots)+4

    def counted_length(self):
        require(type(self.magic)is bytes and self.magic in (b"HLPTKIN1",b"HLPRUNS1",b"HLPTKOT1"),"wire magic plan")
        require(type(self.total)is int and 3<=self.total<=34 and type(self.index)is int and 0<=self.index<self.total,"wire stage plan")
        require(type(self.boundary)is bool and type(self.slots)is tuple and 1<=len(self.slots)<=64,"wire slot plan")
        size=88+32*int(self.boundary)+96+32
        for n,e,d,terms in self.slots:
            require(all(type(v)is int for v in (n,e,d,terms))and 0<=n<=64 and 1<=e<=2 and 1<=d<=5 and 0<=terms<=65536,"wire slot dimensions")
            size+=16*(1+(n+e)*(d+1)+terms)
        size+=2*1024*16+256*(8+self.mask_rows*8+32+12*32)
        require(type(self.openings)is tuple and 1<=len(self.openings)<=4,"wire opening plan")
        for name,g,groups in self.openings:
            require(type(name)is str and type(groups)is int and 0<=groups<=4096,"wire group plan")
            g.validate()
            depth=g.nn.bit_length()-1
            size+=(groups+1)*(g.n+g.q_pad)*16+g.checks*(8+g.rows*8+32+depth*32)
        require(size<=MAX_SEGMENT,"wire counted segment cap")
        return size


class Reader:
    def __init__(self,raw,arrays):
        require(isinstance(raw,(bytes,bytearray,memoryview)),"wire byte buffer")
        self.raw=memoryview(raw);self.arrays=arrays;self.pos=0;self.first={};self.reads=0

    def take(self,count,category):
        require(type(count)is int and count>=0 and self.pos+count<=len(self.raw),"truncated wire "+category)
        first=self.pos;self.pos+=count;self.reads+=1
        self.first.setdefault(category,{"offset":first,"bytes":count})
        return self.raw[first:self.pos]

    def fixed(self,expected,category):
        require(self.take(len(expected),category)==expected,"wire/capture "+category)

    def integer(self,expected,category,bound=None):
        require(type(expected)is int and 0<=expected<1<<64,"wire observed integer "+category)
        value=struct.unpack("<Q",self.take(8,category))[0]
        require(bound is None or value<bound,"wire column index bound")
        require(value==expected,"wire/capture "+category)

    def vector(self,observed,kind,count,category):
        values=vector_values(observed,kind,count,self.arrays)
        raw=self.take(count*(8 if kind=="fp"else 16),category)
        require(all(v[0]<P for v in struct.iter_unpack("<Q",raw)),"noncanonical wire field "+category)
        if hasattr(values,"raw"):expected=values.raw
        elif kind=="fp":expected=b"".join(struct.pack("<Q",v)for v in values)
        else:expected=b"".join(struct.pack("<QQ",*field(v))for v in values)
        require(raw==expected,"wire/capture "+category)

    def columns(self,observed,*,count,rows,bound,depth,prefix):
        require(type(observed)is list and len(observed)==count,"wire observed column count")
        for column in observed:
            self.integer(column["index"],prefix+".index",bound)
            self.vector(column["values"],"fp",rows,prefix+".column")
            self.fixed(digest_bytes(column["salt"]),prefix+".salt")
            require(type(column["path"])is list and len(column["path"])==depth,"wire observed path depth")
            for digest in column["path"]:self.fixed(digest_bytes(digest),prefix+".path")


def compare_stage_wire(raw,stage,*,binding,plan,arrays):
    counted=plan.counted_length()
    require(len(raw)==counted,"wire exact counted segment length")
    require(type(binding)is bytes and len(binding)==32,"wire trusted run binding")
    require(type(stage["segment_bytes"])is int and stage["segment_bytes"]==counted,"wire/capture segment size")
    r=Reader(raw,arrays)
    r.fixed(plan.magic,"header.magic");r.fixed(binding,"header.binding")
    r.integer(plan.total,"header.total");r.integer(plan.index,"header.index")
    r.fixed(digest_bytes(stage["start_tag"]),"header.start_tag")
    if plan.boundary:r.fixed(digest_bytes(stage["boundary_committed"]["root"]),"root.B")
    else:require(stage["boundary_committed"]is None,"wire absent boundary")
    for name in ("a","h","mask"):r.fixed(digest_bytes(stage[name+"_root"]),"root."+name)
    require(len(stage["arguments"])==len(plan.slots),"wire/capture slot count")
    for arg,(n,e,d,terms)in zip(stage["arguments"],plan.slots):
        require(tuple(arg[k]for k in ("main","extension","degree"))==(n,e,d),"wire/capture slot geometry")
        r.vector([arg["scalar"]],"fp2",1,"slot.scalar")
        require(len(arg["rounds"])==n+e,"wire/capture round count")
        for values in arg["rounds"]:r.vector(values,"fp2",d+1,"slot.round")
        r.vector(arg["terminals"],"fp2",terms,"slot.terminal")
    mask=stage["mask"]
    r.vector(mask["q"],"fp2",1024,"M.q");r.vector(mask["prox"],"fp2",1024,"M.prox")
    r.columns(mask["columns"],count=256,rows=plan.mask_rows,bound=4096,depth=12,prefix="M")
    require([o["role"]for o in stage["roles"]]==[name for name,_,_ in plan.openings],"wire/capture opening order")
    for opening,(name,g,groups)in zip(stage["roles"],plan.openings):
        require(len(opening["groups"])==groups,"wire/capture fixed group count")
        for group in opening["groups"]:r.vector(group["vector"],"fp2",g.n+g.q_pad,"PCS.group")
        r.vector(opening["proximity_vector"],"fp2",g.n+g.q_pad,"PCS.prox")
        r.columns(opening["columns"],count=g.checks,rows=g.rows,bound=g.nn,depth=g.nn.bit_length()-1,prefix="PCS")
    r.fixed(digest_bytes(stage["end_tag"]),"trailer.end_tag")
    require(r.pos==len(raw),"trailing wire bytes")
    return {"status":"ALL_SERIALIZED_STAGE_VALUES_MATCH_CAPTURE","stage":plan.index,"bytes":r.pos,"reads":r.reads,
            "first_spans":r.first,"proof_or_privacy_acceptance":False}

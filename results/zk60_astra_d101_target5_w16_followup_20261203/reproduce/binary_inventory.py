"""Read source pins, executable hashes and final Mach-O text sizes for the layout study."""
import hashlib
import json
from pathlib import Path
import struct
import sys

def sections(exe):
    data=exe.read_bytes()
    magic,cpu,sub,ftype,ncmds,sz,flags,reserved=struct.unpack_from("<8I",data)
    assert magic==0xfeedfacf and cpu==0x100000c and ftype==2
    cursor=32;found={}
    for _ in range(ncmds):
        cmd,size=struct.unpack_from("<II",data,cursor)
        assert size>=8
        if cmd==0x19:
            seg=struct.unpack_from("<16s",data,cursor+8)[0].rstrip(b"\0").decode()
            n,=struct.unpack_from("<I",data,cursor+64)
            for i in range(n):
                pos=cursor+72+i*80
                sec,owner,addr,length,off=struct.unpack_from("<16s16sQQI",data,pos)
                if owner.rstrip(b"\0")==b"__TEXT" and sec.rstrip(b"\0")==b"__text":
                    assert seg=="__TEXT" and "length" not in found
                    found=dict(length=length,virtual_address=addr,file_offset=off,
                               text_sha256=hashlib.sha256(data[off:off+length]).hexdigest())
        cursor+=size
    assert cursor==32+sz and found["length"]>0
    return dict(**found,executable_bytes=len(data),sha256=hashlib.sha256(data).hexdigest())

def collect(root):
    result={}
    for setting in ("P","C","L"):
        work=root/setting
        drv=json.loads((work/"driver.json").read_bytes())
        bins={k:sections(work/f"target-instrumented-{k}/release/examples/zk60_classify") for k in ("cpu","metal")}
        assert all(v["sha256"]==drv["programs"][k]["sha256"] for k,v in bins.items())
        result[setting]=dict(driver=drv,binaries=bins)
    delta={k:{v:result[v]["binaries"][k]["length"]-result["P"]["binaries"][k]["length"] for v in ("C","L")} for k in ("cpu","metal")}
    return dict(arms=result,text_length_delta_bytes=delta)
if __name__=="__main__":
    data=collect(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(json.dumps(data,indent=2)+"\n")

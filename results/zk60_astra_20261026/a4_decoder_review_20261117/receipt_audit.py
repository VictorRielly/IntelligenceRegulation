"""Independent bounded reader for saved T envelopes; not a proof verifier."""
import hashlib
import os
from pathlib import Path
import stat
import struct

HEADER=196
MAX_FRAME=128<<20
CASES=('black','white','coordinates')
ROLES=('honest','Rq','Rk','Rv','Rao','Rg','Ru','Rd','Rs','Ro','Nr','Ms',
       'input_row_padding','input_column_padding','output_row_padding','output_column_padding')


def require(value,message):
    if not value: raise ValueError(message)


def header(data,case,role,total_bytes):
    require(len(data)==HEADER,'header extent')
    magic,version,case_id,kind,position,length=struct.unpack('<8sIIIQQ',data[:36])
    require(magic==b'AIDEC001' and version==1,'magic or version')
    require(case in CASES and role in ROLES and case_id==CASES.index(case) and kind==ROLES.index(role),
            'case or role')
    require(0<length<=MAX_FRAME and total_bytes==HEADER+length,'frame extent')
    expected=149*4096 if kind in (12,14) else 3072 if kind in (13,15) else 0
    require(position==expected,'mutation position')
    names=('model','context','input_root','output_root','frame_sha256')
    result={name:data[36+32*k:68+32*k].hex() for k,name in enumerate(names)}
    result.update(case=case,role=role,position=position,frame_bytes=length,file_bytes=total_bytes)
    return result


def inspect(path,case,role):
    path=Path(path)
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,'rb') as stream:
        meta=os.fstat(stream.fileno())
        require(stat.S_ISREG(meta.st_mode) and HEADER<meta.st_size<=HEADER+MAX_FRAME,'regular bounded file')
        prefix=stream.read(HEADER)
        result=header(prefix,case,role,meta.st_size)
        frame_hash=hashlib.sha256(); file_hash=hashlib.sha256(prefix); left=result['frame_bytes']
        while left:
            chunk=stream.read(min(left,1<<20))
            require(bool(chunk),'truncated frame')
            left-=len(chunk);frame_hash.update(chunk);file_hash.update(chunk)
        require(not stream.read(1),'trailing bytes')
        require(frame_hash.hexdigest()==result['frame_sha256'],'frame hash')
        require(os.fstat(stream.fileno()).st_size==meta.st_size,'file extent changed')
    result.update(file_sha256=file_hash.hexdigest(),maximum_read_bytes=1<<20,
                  cryptographic_verification=False,roots_independently_reconstructed=False)
    return result


def selfcheck():
    payload=b'controlled parser fixture'
    data=struct.pack('<8sIIIQQ',b'AIDEC001',1,0,0,0,len(payload))+bytes(range(128))+hashlib.sha256(payload).digest()
    good=header(data,'black','honest',HEADER+len(payload))
    require(good['frame_bytes']==len(payload),'good parser control')
    count=0
    for at in (0,8,12,16,20,28):
        bad=bytearray(data);bad[at]^=1
        try:header(bad,'black','honest',HEADER+len(payload))
        except ValueError:count+=1
        else:raise AssertionError('changed header accepted')
    for n in (0,8,HEADER-1):
        try:header(data[:n],'black','honest',HEADER+len(payload))
        except ValueError:count+=1
        else:raise AssertionError('short header accepted')
    for total in (HEADER,HEADER+len(payload)-1,HEADER+len(payload)+1):
        try:header(data,'black','honest',total)
        except ValueError:count+=1
        else:raise AssertionError('wrong total accepted')
    return {'passed':True,'header_refusal_controls':count,'native_verifier_run':False}


if __name__=='__main__':
    import json
    print(json.dumps(selfcheck()))

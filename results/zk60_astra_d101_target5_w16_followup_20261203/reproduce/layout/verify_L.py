"""Check P/C hashes, the linked no-op range, and no direct branch into it."""
import os
from pathlib import Path
import hashlib
import json
import re
import subprocess

work = Path(os.environ["T5_LAYOUT_WORK"]).resolve()
base = Path(os.environ["T5_TIMING_STAGE"]).resolve()
llvm = Path('/Library/Developer/CommandLineTools/usr/bin')

def run(name, *args):
    return subprocess.check_output([llvm/name,*args],text=True)

def checksum(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def example(p, role):
    return p/f'target-instrumented-{role}/release/examples/zk60_classify'

def size(p):
    m = re.search(r'^\s*\d+\s+__text\s+([a-fA-F0-9]+)\s+([a-fA-F0-9]+)\s+TEXT',run('llvm-objdump','--section-headers',p),re.M)
    assert m is not None, p
    return int(m[1],16)

rows = {}
for role in ('metal','cpu'):
    P,C,L = (example(p,role) for p in (base/'parent',base/'candidate',work))
    for candidate in (P,C):
        arm = candidate.relative_to(base).parts[0]
        expect = json.loads((base/arm/'validated-binaries.json').read_bytes())['binaries'][f'instrumented-{role}']
        assert checksum(candidate) == expect['sha256']
    sz = {name:size(p) for name,p in zip('PCL',(P,C,L))}
    assert sz['C']-sz['P'] == 5280
    nm = run('llvm-nm','--defined-only','--numeric-sort',L)
    def symbol(name):
        hits = re.findall(r'^([a-fA-F0-9]+)\s+(\w)\s+_'+name+r'$',nm,re.M)
        assert len(hits) == 1, (role,name,hits)
        return int(hits[0][0],16),hits[0][1]
    start,kind = symbol('zk60_t5_layout_control_never')
    anchor,anchor_kind = symbol('zk60_t5_layout_control_keep')
    assert kind.lower() == 't' and anchor != start
    end = start+5280
    dump = run('llvm-objdump','-d','--no-show-raw-insn',f'--start-address={start:#x}',f'--stop-address={end:#x}',L)
    insns = [(int(a,16),op) for a,op in re.findall(r'^\s*([a-fA-F0-9]+):\s+(\w+)',dump,re.M)]
    assert insns == [(start+4*i,'nop') for i in range(1319)] + [(end-4,'ret')], (role,insns[:10],insns[-10:])
    insn = re.compile(r'^\s*([a-fA-F0-9]+):\s+((?:b(?:l|\.[a-z]+)?|cbn?z|tbn?z))\s+(.*)$')
    with subprocess.Popen([llvm/'llvm-objdump','-d','--no-show-raw-insn',L],stdout=subprocess.PIPE,text=True) as proc:
        incoming=[]
        for line in proc.stdout:
            m=insn.match(line)
            if not m: continue
            target=re.search(r'(?<!#)\b0x([0-9a-fA-F]+)\s*(?:<[^>]*>)?\s*$',m[3])
            if '_zk60_t5_layout_control_never' in m[3] or (target and start <= int(target[1],16) < end):
                incoming.append(line.rstrip())
        assert proc.wait() == 0
    assert not incoming, incoming
    rows[role] = dict(binary=str(L),sha256=checksum(L),bytes=L.stat().st_size,text_bytes=sz,
                      deltas=dict(c_vs_p=sz['C']-sz['P'],l_vs_p=sz['L']-sz['P']),staged_payload_text_bytes=end-start,
                      inert_function_start=hex(start),retained_anchor=hex(anchor),retained_anchor_kind=anchor_kind,
                      direct_branches_into_payload=incoming)
(work/'artifact-L.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps(rows,indent=2))

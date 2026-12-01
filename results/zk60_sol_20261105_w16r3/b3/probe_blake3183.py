#!/usr/bin/env python3
"""Build a bounded hash primitive from the cached, actually built BLAKE3 rlib."""
import datetime
import hashlib
import json
from pathlib import Path
import resource
import subprocess
import time

from d78_blake3_primitive184 import Blake3Primitive

HERE = Path(__file__).resolve().parent
KAT_SOURCE = "https://raw.githubusercontent.com/BLAKE3-team/BLAKE3/master/test_vectors/test_vectors.json"
KEY = b"whats the Elvish word for friend"
CONTEXT = "BLAKE3 2019-12-27 16:29:52 test vectors context"
# First 32 bytes of the official known answers for repeating 0..250 input.
KNOWN = {
    0: ("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
        "92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26",
        "2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d"),
    1: ("2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213",
        "6d7878dfff2f485635d39013278ae14f1454b8c0a3a2d34bc1ab38228a80c95b",
        "b3e2e340a117a499c6cf2398a19ee0d29cca2bb7404c73063382693bf66cb06c"),
    2: ("7b7015bb92cf0b318037702a6cdd81dee41224f734684c2c122cd6359cb1ee63",
        "5392ddae0e0a69d5f40160462cbd9bd889375082ff224ac9c758802b7a6fd20a",
        "1f166565a7df0098ee65922d7fea425fb18b9943f19d6161e2d17939356168e6"),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    report_path = HERE / "D78_BLAKE3_PRIMITIVE_183.json"
    assert not report_path.exists()
    records = []
    for line in (HERE/"logs/d78-build-176.log").read_text().splitlines():
        try:
            record = json.loads(line)
        except json.JSONDecodeError:
            continue
        if record.get("reason") == "compiler-artifact" and record.get("target",{}).get("name") == "blake3":
            records.append(record)
    assert len(records) == 1 and records[0]["package_id"].endswith("#blake3@1.8.7")
    libs = [Path(p) for p in records[0]["filenames"] if p.endswith(".rlib")]
    assert len(libs) == 1 and libs[0].is_file()
    lib = libs[0]
    before = sha(lib)
    guard = json.loads((HERE/"logs/d78-build-176.guard.json").read_text())
    assert guard["exit"] == guard["child_rc"] == 0 and not guard["guard_killed"]
    out = HERE/"d78-blake3-probe183"
    out.mkdir(exist_ok=True)
    binary = out/"worker"
    started = time.monotonic()
    assert all(len(want)==64 for wants in KNOWN.values() for want in wants)
    build = subprocess.run(["rustc","--edition=2021","-O","-C","codegen-units=1","-C","lto=fat",
                            "--extern","blake3="+str(lib),"-L","dependency="+str(lib.parent),
                            str(HERE/"d78_blake3_worker183.rs"),"-o",str(binary)],capture_output=True,text=True,timeout=45)
    (out/"build.log").write_text(build.stdout+build.stderr)
    assert build.returncode == 0, build.stderr[-4000:]
    peak_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert peak_rss < 1536*1024*1024, peak_rss
    assert sha(lib) == before
    answers = 0
    streaming = 0
    with Blake3Primitive(prepared_binary=binary) as primitive:
        modes = [{},{"key":KEY},{"context":CONTEXT}]
        for length,wants in KNOWN.items():
            data = bytes(range(length))
            for mode,want in zip(modes,wants):
                assert primitive.hash(data,**mode).hex() == want,(length,mode)
                answers += 1
        for length in [63,64,65,1023,1024,1025,65535,65536,65537,1048579]:
            data = bytes(i%251 for i in range(length))
            for mode in modes:
                want = primitive.hash(data,**mode,length=131)
                chunks = (memoryview(data)[i:i+997] for i in range(0,len(data),997))
                assert primitive.hash_chunks(chunks,len(data),**mode,length=131) == want
                assert primitive.hash(data,**mode) == want[:32]
                streaming += 1
        # Distinct mode, key and context must not silently collapse.
        data = b"public D78 transcript primitive control"
        values = [primitive.hash(data),primitive.hash(data,key=KEY),primitive.hash(data,key=bytes(32)),
                  primitive.hash(data,context=CONTEXT),primitive.hash(data,context=CONTEXT+" changed")]
        assert len(set(values)) == len(values)
    # Malformed framing stops this fixed primitive; it cannot select any action.
    import struct
    bad = subprocess.run([str(binary)],input=struct.pack("<BHQH",255,0,0,32),capture_output=True,timeout=3)
    assert bad.returncode == 2 and bad.stdout == b""
    pins = {str(p.relative_to(HERE) if p.is_relative_to(HERE) else p):sha(p) for p in
            [Path(__file__),HERE/"d78_blake3_worker183.rs",HERE/"d78_blake3_primitive184.py",lib,binary,out/"build.log",HERE/"logs/d78-build-176.log"]}
    report = {"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "status":"STANDARD_BLAKE3_KNOWN_ANSWERS_AND_STREAMING_PASS","binary_sha256":sha(binary),
              "package":records[0]["package_id"],"known_answer_source":KAT_SOURCE,
              "known_answers":answers,"streaming_and_xof_cases":streaming,"mode_separation_cases":5,
              "malformed_frame_refused":True,"wall_seconds":time.monotonic()-started,"compile_child_peak_rss_bytes":peak_rss,"host_requests":0,
              "initial_attempt":"Original optional /usr/bin/time -l instrumentation was denied sysctl kern.clockrate after producing the binary. Source, timing log and binary preserved under initial-time-meter-failure. Direct rustc uses getrusage instead. KAT strings normalized to exactly32byte prefixes during preflight. No permission setting or guard change.",
              "scope":"Cached standard BLAKE3 primitive only; no native proof, field, transcript or PCS logic linked. Fixed three hash modes over bounded public stdin, at most128MiB input/1KiBoutput, no files/network/commands. Independent Python gate must still verify protocol and privacy.","pins":pins}
    with report_path.open("x") as f:
        json.dump(report,f,indent=2);f.write("\n")
    print(json.dumps({k:report[k] for k in ["known_answers","streaming_and_xof_cases","malformed_frame_refused","host_requests","wall_seconds"]}))


if __name__ == "__main__":
    main()

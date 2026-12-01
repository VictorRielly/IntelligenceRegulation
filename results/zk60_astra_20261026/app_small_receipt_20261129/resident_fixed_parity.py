"""Exercise the 26-block resident service on both sides of the public validation change."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from boundary_run import POLICY, REPO, local_export, require, sha
from proven_media.classifier_cli import CONTEXT
from check_integration import NATIVE
from check_speed_batch2 import run, write
from profile_revision2 import qualified_fixture
from run_resident_price import PATCH_PIN, PROBE_PIN
from run_trained import full_source_hash

JOINT = REPO/"results/zk60_sol_20261105_w16r3/b6b/classifier/joint_boundary"
OVERLAY = JOINT/"j_fixed_caller_review/J_FIXED_CALLER_BATCH3.patch"
OVERLAY_SHA = "62c8a668bea817f2f774399f14212c9853d602bfd14d46de5416d1ddf01a213c"
START = {"reference":"6ef63f8461ce0bc8a02e0bbe1b940578cec1ded42914a0fa39a826890ba80df7",
         "candidate":"b148b7159b9a5cd3dad5d00df24f4f7a75163182ca086a46620c66f9f0d92e22"}
PB = Path("hashline/src/private_block")
CLI = PB/"token_io/classify_cli.rs"
EXAMPLE = "resident_fixed_service"
PROFILE = "hashline-zk-mr1/private-classify-run-shieldstral-3b-t128-w16b6b-dev-only/2"
IDENTITY = "436fe34a4527d248b510280e6d1910e40ff53263629d06d539da748179ee1224"


def once(text, old, new):
    require(text.count(old) == 1, "unique source anchor " + old[:90])
    return text.replace(old, new)


def instrument(tree, role):
    # Keep the production asynchronous encoder and writer dispatch. Only its
    # final file store becomes a request-local vector for CPU verification.
    sink = tree/PB/"run_sink.rs"
    s = once(sink.read_text(), "pub(crate) struct DirSink {",
             "pub(crate) struct DirSink {\n    pub(crate) fixture_frames: Vec<Vec<u8>>,")
    s = once(s, "Ok(DirSink { dir:", "Ok(DirSink { fixture_frames: Vec::new(), dir:")
    inside = s.index("impl SegmentSink for DirSink")
    start = s.index("        let name = segment_file_name(k);", inside)
    end = s.index("        self.lengths.push(bytes.len());", start)
    s = s[:start] + s[end:]
    sink.write_text(once(s, "self.digests.push(digest_hex(&bytes));",
                         "self.digests.push(digest_hex(&bytes));\n        self.fixture_frames.push(bytes);"))

    cli = tree/CLI
    s = once(cli.read_text(), "fn prove_with_public(f: &[(String, String)], shared: Option<SharedProve<'_>>) -> Result<(), String> {",
             """fn prove_with_public(f: &[(String, String)], shared: Option<SharedProve<'_>>) -> Result<(), String> {
    if !classify_host_fast_on() || shared.as_ref().and_then(|s| s.blocks).map(|k| k.len()) != Some(26) {
        return Err("resident fixture requires the trained retained host-fast service".into());
    }""")
    start = s.index("fn prove_with_public_fast(")
    end = s.index("\n}\n", start)
    fast = s[start:end]
    fast = once(fast, "    let vr = cp.verdict_row();", """    if seal_loads != 0 || kept_witnesses.iter().filter(|x| x.is_some()).count() != 26 {
        return Err("resident fixture expected 26 freshly built and retained witnesses".into());
    }
    let vr = cp.verdict_row();""")
    finish = fast.index("    let prove_s = t.elapsed().as_secs_f64();")
    fast = fast[:finish]+'''    if src.parity != 26 || disk.fixture_frames.len() != 28 {
        return Err("incomplete resident fixture".into());
    }
    st.check_written_lengths(disk.lengths())?;
    for (k, (n, digest)) in disk.lengths().iter().zip(disk.digests()).enumerate() {
        eprintln!("RESIDENT-FRAME|{k}|{n}|{digest}");
    }
    verify_classify_run_with(&st, run_blocks, bound, &disk.fixture_frames, VerifierPolicy { min_whole_run_bits: 97 })?;
    eprintln!("RESIDENT-VERIFIED|26|28|97");
    drop(dec);
    Err("resident fixture completed after in-memory CPU verification".into())'''
    s = s[:start]+fast+s[end:]
    start = s.index("fn seal_chain_keeping_fast(")
    end = s.index("\n}\n", start)
    section = s[start:end]
    section = once(section, "        let w = super::super::witness::", '        eprintln!("RESIDENT-SEAL|{k}");\n        let w = super::super::witness::')
    cli.write_text(s[:start]+section+s[end:])
    if role == "candidate":
        wit = tree/PB/"witness.rs"
        wit.write_text(once(wit.read_text(), "            return build_accuracy_with(sh, blk.attention(),",
                            '            eprintln!("RESIDENT-REUSE|checked-public-block");\n            return build_accuracy_with(sh, blk.attention(),'))
    # The upstream trace covers the ordinary block loop. Observe the same
    # cursor immediately before the real fast caller dispatches this block.
    path = tree/PB/"token_io/classify_run.rs"
    point = "                dispatcher.send_block(k + 1, seg,"
    s = once(path.read_text(), point, '''                {
                    let state = tr.state().iter().map(|b| format!("{b:02x}")).collect::<String>();
                    let (counter, offset) = rng.d84_fixed_caller_cursor();
                    eprintln!("RESIDENT-BLOCK|{}|{state}|{}|{counter}|{offset}", k+1, tr.counter());
                }
'''+point)
    path.write_text(s)
    path = tree/"hashline/examples"/(EXAMPLE+".rs")
    require(not path.exists(), "new dedicated test-only service entry")
    path.write_text('''fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(hashline::private_block::classify_serve_command(&args));
}
''')


def prepare(root, price):
    original = json.loads((price/"source.json").read_bytes())
    require(sha(OVERLAY) == OVERLAY_SHA and original["patch_sha256"] == PATCH_PIN
            and original["probe_sha256"] == PROBE_PIN, "pinned public digest checks and H/RNG instrumentation")
    arms = {}
    for role, pin in START.items():
        info = original["roles"][role]
        source = price/info["tree"]/NATIVE
        work = root/role
        tree = work/NATIVE
        require(info["inventory"] == full_source_hash(source/"hashline", True) == pin, "same resident price input")
        shutil.copytree(source, tree, ignore=shutil.ignore_patterns("target"))
        includes = [f"--include={NATIVE}/{name}" for name in (
            PB/"block_compact.rs", PB/"endpoint_g.rs", PB/"protocol.rs", PB/"token_io/classify_run.rs",
            "wide/row_fold/native.rs", "zkp-core/src/rng.rs")]
        for options in (["--check"], [], ["--check","--reverse"]):
            subprocess.run(["git","apply",*options,*includes,OVERLAY],cwd=work,check=True)
        require("J-CALLER-H|" in (tree/PB/"protocol.rs").read_text(), "shared H prefix and both zero-sum row hashes")
        instrument(tree,role)
        arms[role] = full_source_hash(tree/"hashline", True)
    write(root/"source.json",dict(commit=original["commit"], price_source_sha256=sha(price/"source.json"),
          start=START, arms=arms, public_reuse_patch=PATCH_PIN, shared_test_overlay=OVERLAY_SHA,
          driver_sha256=sha(Path(__file__)), test_only=True))


def read_case(log, role):
    lines = log.splitlines()
    def rows(marker, pattern):
        values = [s.removeprefix(marker+"|") for s in lines if s.startswith(marker+"|")]
        require(all(re.fullmatch(pattern,s) for s in values), "malformed "+marker)
        return [v.split("|") for v in values]
    h = r"[a-f0-9]{64}"
    frames = rows("RESIDENT-FRAME",rf"\d+\|\d+\|{h}")
    blocks = rows("RESIDENT-BLOCK",rf"\d+\|{h}\|\d+\|\d+\|\d+")
    masks = rows("J-CALLER-H",rf"\d+\|{h}\|{h}\|{h}\|\d+\|\d+")
    require([int(r[0]) for r in frames] == list(range(28)) and all(int(r[1])>0 for r in frames)
            and [int(r[0]) for r in blocks] == list(range(1,27)), "complete ordered frames and blocks")
    require(len(masks)==26 and all(int(r[0])>0 and r[2]!=r[3] for r in masks), "26 observed H prefixes and zero-sum rows")
    sequence = [line.split("|",1)[0] for line in lines if line.startswith(("J-CALLER-H|","RESIDENT-BLOCK|"))]
    require(sequence==["J-CALLER-H","RESIDENT-BLOCK"]*26,"H prefix and transcript belong to the same ordered block")
    require(rows("RESIDENT-SEAL",r"\d+") == [[str(i)] for i in range(26)]
            and len(rows("RESIDENT-REUSE","checked-public-block")) == (26 if role=="candidate" else 0)
            and rows("RESIDENT-VERIFIED",r"26\|28\|97") == [["26","28","97"]], "real reuse branch and complete CPU guest")
    events = [json.loads(line) for line in lines if line.startswith('{"event":')]
    require([e["event"] for e in events] == ["serve-start","served","served","serve-end"], "one live service, two ordered requests")
    start, bad, valid, end = events
    require(start["run_profile"]==PROFILE and start["trained_statement_identity"]==IDENTITY and start["blocks"]==26
            and start["lanes"]==1 and start["lane_threads"]==8 and start["witness_cache_bytes"]==16*(1<<30)
            and start["seal_ahead"] is False and end["requests"]==2 and end["accepted"]==0,
            "correct startup and controlled stop before publication")
    require([q["id"] for q in (bad,valid)]==["invalid-chunk","complete"] and
            all(q["status"]=="refused" and q["events"][-1].get("event")=="refused" and
                q["events"][-1].get("detail")=="owner-private" for q in (bad,valid)) and
            not any(e.get("event")=="segment" for e in bad["events"]) and
            [e["index"] for e in valid["events"] if e.get("event")=="segment"]==list(range(28)),
            "invalid request before any frame, followed by all frames on the same service")
    return dict(frames=frames,blocks=blocks,h_prefixes=masks,refusal=bad["events"][-1])


def case_child(root, role, fixture):
    from proven_media.w16r2_runtime import NATIVE_SETTINGS
    export = local_export("prove")
    out = Path(tempfile.mkdtemp(prefix=role+"-requests-",dir=root))
    diagnostics = out/"diagnostics"
    requests = []
    for name, index in (("invalid-chunk",1),("complete",0)):
        parent = out/name
        (parent/"public").mkdir(mode=0o700,parents=True)
        requests.append(dict(id=name, chunk=index, policy=POLICY, content_file=str(fixture/"content.ids"),
                             seq_dir=str(fixture/"activations/chunk"),out=str(parent/"public/receipt"),owner_dir=str(parent/"owner")))
    exe = root/("target-"+role)/"release/examples"/EXAMPLE
    env = {k:v for k,v in os.environ.items() if not k.startswith(("HL_","A26_FIXED_","DYLD_"))}
    env.update(NATIVE_SETTINGS)
    env.update(HL_GPU="0",HL_GPU_REQUIRED="0",HL_PB_ORACLE="0",HL_PB_TIMING="0",HL_A28_SEAL_AHEAD="0",
               HL_OWNER_PRIVATE_DIR=str(diagnostics))
    cmd = [exe,"--export",export,"--tables",export/"token_io","--policies",POLICY,"--label",CONTEXT,
           "--lanes","1","--lane-threads","8","--witness-cache-gib","16","--dev-w16b6b-v2-public-content-only"]
    subprocess.run(cmd,input="".join(json.dumps(q)+"\n" for q in requests),text=True,env=env,check=True)
    log = diagnostics/"refusals.log"
    require([p for p in out.rglob("*") if p.is_file()] == [log] and log.stat().st_mode & 0o077 == 0,
            "only the private refusal log on disk")
    refusals = [json.loads(line) for line in log.read_text().splitlines()]
    require([(e["command"],e["detail"]) for e in refusals] == [
        ("classify-serve","classifier chunks: chunk 1 of a 52-id content (the plan gives 1 chunks)"),
        ("classify-serve","resident fixture completed after in-memory CPU verification")],
        "the invalid chunk and completed request reached their respective stop points")


def execute(root, fixture):
    src=json.loads((root/"source.json").read_bytes())
    require(src["driver_sha256"]==sha(Path(__file__)) and src["shared_test_overlay"]==sha(OVERLAY)
            and src["test_only"] is True,"pinned parity harness")
    pins = qualified_fixture(fixture)
    readings, evidence = {}, {}
    for role in START:
        tree = root/role/NATIVE
        require(src["arms"][role]==full_source_hash(tree/"hashline",True),"complete parity source "+role)
        target = root/("target-"+role)
        run(root,role+"-build",["cargo","build","--release","--offline","--locked","--no-default-features",
            "--example",EXAMPLE,"--manifest-path",tree/"hashline/Cargo.toml","--target-dir",target,"-j","3"],"build",12,24,2400)
        label=role+"-parity"
        raw=run(root,label,[sys.executable,"-IB",Path(__file__),"child",root,"--role",role,"--fixture",fixture],"cpu",24,48,1800)
        readings[role]=read_case(raw.decode(),role)
        evidence[role]=dict(executable_sha256=sha(target/"release/examples"/EXAMPLE),
                            log_sha256=sha(root/(label+".log")),guard_sha256=sha(root/(label+".guard.json")))
    require(readings["reference"]==readings["candidate"],"matched 28 full frame hashes, 26 H prefixes and transcript/RNG cursors, and refusal")
    write(root/"RESIDENT_FIXED_PARITY.json",dict(source=src,fixture=pins,evidence=evidence,matched=readings["reference"],
                                                 test_only=True,saved_public_or_owner_files=0))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("prepare","run","child"))
    p.add_argument("root",type=Path)
    p.add_argument("--price",type=Path)
    p.add_argument("--fixture",type=Path)
    p.add_argument("--role",choices=tuple(START))
    a=p.parse_args()
    root=a.root.resolve(strict=True)
    if a.action=="child":
        case_child(root,a.role,a.fixture.resolve(strict=True))
    else:
        with (root/"resident-fixed.lock").open("a") as lock:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
            if a.action=="prepare":
                prepare(root,a.price.resolve(strict=True))
            else:
                execute(root,a.fixture.resolve(strict=True))

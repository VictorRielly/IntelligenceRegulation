"""Make a detached source-only observer tree from an authenticated Target 4 timing arm."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
NATIVE = Path("ops/zkp-mvp/gpu-metal")
GPU = NATIVE / "hashline/src/gpu"
PB = NATIVE / "hashline/src/private_block"
WIDE = NATIVE / "wide"
PROBE = "zk60_b6b_opening_dev::row_fold::native::commit_probe"
PINS = {
    "candidate": "525e794f8176e775c11f3d3d31889e550e0e0a73",
    "parent": "932d6a828d7eb31f3738592c922eb299dd495413",
}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def inventory(root):
    h = hashlib.sha256()
    for p in sorted((path for path in (root / NATIVE).rglob("*") if path.is_file()), key=lambda p: p.as_posix()):
        h.update(f"{digest(p)}  {p.relative_to(root).as_posix()}\n".encode())
    return h.hexdigest()

def replace(path, old, new):
    src = path.read_text()
    if src.count(old) != 1:
        raise ValueError(f"{path.name}: expected one occurrence of {old!r}, got {src.count(old)}")
    path.write_text(src.replace(old, new))

def mark(path, anchor, label, *, before=False, module=PROBE, first=False):
    indent = anchor[:len(anchor) - len(anchor.lstrip())]
    call = f'{module}::mark("{label}");'
    if first:
        call = f"if is_first_chunk {{ {call} }}"
    stmt = indent + call
    replace(path, anchor, stmt + "\n" + anchor if before else anchor + "\n" + stmt)

def overlay(tree, arm):
    native = tree / WIDE / "row_fold/native.rs"
    replace(native, "pub mod ah_trace;", "pub mod ah_trace;\npub mod commit_probe;")
    shutil.copyfile(HERE / "commit_probe.rs", native.with_suffix("") / "commit_probe.rs")
    manifest = tree / WIDE / "native/Cargo.toml"
    replace(manifest, "[dependencies]", '[dependencies]\nlibc = "0.2"')
    lock = tree / NATIVE / "hashline/Cargo.lock"
    pkg = 'name = "zk60-b6b-opening-dev"\nversion = "0.1.0"\ndependencies = ['
    replace(lock, pkg, pkg + '\n "libc",')
    assert 'name = "libc"\nversion = "0.2.189"' in lock.read_text()

    example = tree / NATIVE / "hashline/examples/zk60_classify.rs"
    replace(example, "fn main() {", "fn main() {"+f"\n    {PROBE}::init();")
    compact = tree / PB / "block_compact.rs"
    entry = "    pub(super) fn new(lay: &Layout, mut data: Vec<Fp>, is_h: bool, ntt: &NttTables) -> Result<Self, String> {"
    replace(compact, entry, entry + f"\n        {PROBE}::begin(is_h);")
    mark(compact, "        let (retained_data, packed, masks) = if revision2(lay.shape()) {",
         "source_setup_end", before=True)
    mark(compact, "        let g = compact.source_geometry();", "packing_end", before=True)
    begin = "    fn commit_with_committer("
    end = "    fn root(&self)"
    content = native.read_text()
    pre, rest = content.split(begin, 1)
    src, post = rest.split(end, 1)
    for anchor, name, before in [
        ('        let salt_draw = ah_trace::span("oracle_salt_draw");', "masks_pads_end", True),
        ("        salts.resize_with(size, || coins.salt());", "salt_draw_end", False),
    ]:
        assert src.count(anchor) == 1
        stamp = f'        commit_probe::mark("{name}");'
        src = src.replace(anchor, stamp + "\n" + anchor if before else anchor + "\n" + stamp)
    native.write_text(pre + begin + src + end + post)
    gpu = tree / GPU / "metal_wide_commit.rs"
    mark(gpu, "            let mut encoded = Vec::new();", "output_reserve_start", before=True)
    mark(gpu, "            encoded.resize(total_words, Fp::ZERO);", "output_reserved", before=True)
    mark(gpu, "            encoded.resize(total_words, Fp::ZERO);", "output_zeroed")
    mark(gpu, "            let session = acquire_wide_ntt_session(need_bytes, ntt)", "session_start", before=True)

    wide_gpu = tree / GPU / "metal_wide.rs"
    mutex = '            .map_err(|_| WideEncodeError::new("metal_wide: scratch mutex poisoned"))?;\n        let realloc = match scratch_guard.as_ref() {'
    orig = "        let (tw, hw, hx) = get_twiddles(c, ntt)?;\n        let mut scratch_guard = c"
    replace(wide_gpu, orig, orig.replace("        let mut scratch_guard", f'        {PROBE}::mark("scratch_lock_start");\n        let mut scratch_guard'))
    replace(wide_gpu, mutex, mutex.replace("        let realloc", f'        {PROBE}::mark("scratch_lock_acquired");\n        let realloc'))
    mark(gpu, "            let flag_buf = alloc_shared_buf(&session.device, 4)", "session_end", before=True)
    upload = "                upload_raw_chunk(session.dst_buf(), input, row_start, c_rows, raw_stride);"
    mark(gpu, upload, "upload_start", before=True, first=True)
    mark(gpu, upload, "upload_end", first=True)
    mark(gpu, "                    let d100_stamp=crate::gpu::metal::host_time_s();", "encoding_end", before=True, first=True)

    protocol = tree / PB / "protocol.rs"
    for side in ("A", "H"):
        label = f'ph.mark_bytes(Half::Commit, "{side}: commit (pcs::commit_zk_owned: encode+Merkle, ONE call)"'
        (line,) = [v for v in protocol.read_text().splitlines() if label in v]
        replace(protocol, line, line + f"\n    {PROBE}::flush();")

    fold = tree / GPU / "metal_first_fold.rs"
    if arm == "candidate":
        old = "        let want_cache = fault.is_none() && (force_eq_cache_for_test || eq_shape == EQ_CACHE_SOURCE_SHAPE);"
        replace(fold, old, '''        static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let eligible = *ENABLED.get_or_init(|| match std::env::var("ASTRA_T4_CACHE").as_deref() {
            Ok("on") => true,
            Ok("off") => false,
            _ => panic!("ASTRA_T4_CACHE requires on or off in the diagnostic executable"),
        });
        let want_cache = eligible && fault.is_none() && (force_eq_cache_for_test || eq_shape == EQ_CACHE_SOURCE_SHAPE);''')
        head = "        if self.record_compact {"
        replace(fold, head, head + '''
            let counts = first_fold_eq_cache_stats();
            eprintln!("ASTRA_T4_DISPATCH sessions={} rounds={} tiles={} entries={} declines={}",
                counts.sessions, counts.rounds, counts.dispatched_eval_tiles, counts.table_entries, counts.declines);''')
    else:
        head = "        if self.record_compact {"
        replace(fold, head, head + '\n            eprintln!("ASTRA_T4_DISPATCH sessions=0 rounds=0 tiles=0 entries=0 declines=0");')

def stage(stage_dir, dest, arm):
    src = stage_dir / arm
    manifest = json.loads((src / "source-manifest.json").read_bytes())
    timers = json.loads((src / "timers.json").read_bytes())
    assert manifest["revision"] == timers["revision"] == PINS[arm]
    pre = inventory(src / "instrumented")
    assert pre == timers["instrumented_source_sha256"]
    tree = dest / arm
    tree.mkdir(parents=True, exist_ok=False)
    shutil.copytree(src / "instrumented" / NATIVE, tree / NATIVE)
    overlay(tree, arm)
    paths = sorted(p for p in (tree / NATIVE).rglob("*") if p.is_file())
    changed = {}
    for p in paths:
        rel = p.relative_to(tree)
        old = src / "instrumented" / rel
        if not old.exists() or digest(old) != digest(p):
            changed[str(rel)] = {"before": digest(old) if old.exists() else None, "after": digest(p)}
    return {"revision": PINS[arm], "before": pre, "after": inventory(tree), "changed": changed}

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("stage", type=Path)
    args.add_argument("dest", type=Path)
    a = args.parse_args()
    result = {arm: stage(a.stage, a.dest, arm) for arm in PINS}
    for path, row in result["parent"]["changed"].items():
        if not path.endswith("/metal_first_fold.rs"):
            assert row == result["candidate"]["changed"][path]
    (a.dest / "sources.json").write_text(json.dumps(result, indent=2) + "\n")

if __name__ == "__main__":
    main()

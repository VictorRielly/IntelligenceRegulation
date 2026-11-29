"""Build separate instrumentable source trees for the D84 proof-byte gate.

No fixture hooks are applied by the actual candidate preparer. These new,
owner-only source trees must not be used to build or publish a normal prover.
"""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil

from prepare_batch_round import HERE, INTEGRATED_V1_BASE, edit, materialize, prepare as prepare_round


ROUND_DIFF = {"wide/row_fold.rs", "wide/row_fold/round_kernel.rs",
              "zkp-core/src/kernel.rs", "zkp-core/src/lib.rs"}
BAT_DIFF = {"wide/row_fold/native/bat.rs", "wide/row_fold/native/bat_kernel.rs"}


def source_inventory(root):
    return {p.relative_to(root).as_posix(): sha256(p.read_bytes()).digest()
            for p in root.rglob("*") if p.is_file()}


def seed_only_fixture(hashline):
    wide = hashline.parent / "wide/row_fold/native.rs"
    edit(wide, [("impl Coins {\n", '''impl Coins {
    #[doc(hidden)]
    pub fn d84_scratch_fixture(seed: u64) -> Self {
        Self(ZkRng::new(seed, b"d84-public-first-block/wide"))
    }
''')])
    pb = hashline / "src/private_block"
    edit(pb / "block_compact.rs", [
        ("let mut coins = Coins::from_os().map_err(err)?;\n        let data", "let mut coins = Coins::d84_scratch_fixture(if is_h { 0xd842 } else { 0xd841 });\n        let data"),
        ("let mut coins = Coins::from_os().map_err(err)?;\n    tower(lay)?", "let mut coins = Coins::d84_scratch_fixture(0xd843);\n    tower(lay)?"),
    ])
    edit(pb / "endpoint_g.rs", [
        ('ZkRng::from_os(&seed_domain(spec, role)).map_err(|_| "general endpoint: secret entropy unavailable")?',
         'ZkRng::new(0xd840, &seed_domain(spec, role))'),
    ])
    tok = pb / "token_io"
    edit(tok / "classify_run.rs", [
        ('ZkRng::from_os(&super::super::hash_domain::run_seed_domain(st.profile())).map_err(|e| format!("classifier run randomness: {e}"))?',
         'ZkRng::new(0xd844, &super::super::hash_domain::run_seed_domain(st.profile()))'),
        ("        let bytes = wire::encode_segment(&seg, &lay, st.block_geom(k)?, &binding, &start, &end)?;", '''        if k == 0 {
            let state = tr.state().iter().map(|b| format!("{b:02x}")).collect::<String>();
            eprintln!("D84-FIXTURE-TRANSCRIPT|{state}|{}", tr.counter());
        }
        let bytes = wire::encode_segment(&seg, &lay, st.block_geom(k)?, &binding, &start, &end)?;'''),
    ])
    edit(tok / "classify_cli.rs", [
        ("        SegmentSink::accept(&mut disk, k, bytes)?;\n        event", '''        // The sole input stage must not be persisted in this fixture binary.
        if k != 0 { return Err("D84 fixture must stop before writing a block".into()); }
        drop(bytes);
        event'''),
    ])
    edit(pb / "wire.rs", [
        ('''    Ok(out)
}

/// Decode segment `k`.''', '''    if wide && g.k == 1 {
        use sha2::{Digest as _, Sha256};
        eprintln!("D84-FIXTURE-FRAME|{}|{:x}", out.len(), Sha256::digest(&out));
        return Err("D84 fixture completed the first block without writing a receipt".into());
    }
    Ok(out)
}

/// Decode segment `k`.'''),
    ])
    shutil.copyfile(HERE / "seeded_first_block.rs", hashline / "examples/d84_first_block_fixture.rs")


def source_digest(root):
    d = sha256()
    for path in sorted(root.rglob("*")):
        if path.is_file():
            d.update(path.relative_to(root).as_posix().encode() + b"\0" + sha256(path.read_bytes()).digest())
    return d.hexdigest()


def assemble(work, variant="round", round_result=None):
    if (variant == "batch-next") != (round_result is not None):
        raise ValueError("batch-next requires the completed round parity record; round takes no prior record")
    expected = None
    if round_result is not None:
        raw = round_result.read_bytes()
        result = json.loads(raw)
        if (result["reference_commit"] != INTEGRATED_V1_BASE
                or result.get("variant", "round") != "round"
                or sorted(entry["workers"] for entry in result["candidate"].values()) != [1, 3, 8]):
            raise ValueError("round evidence must cover the tagged baseline and all three worker counts")
        expected = {"sha256": sha256(raw).hexdigest(), "comparison": result["comparison"]}

    os.umask(0o077)
    work.mkdir(mode=0o700)
    if variant == "round":
        reference = materialize(work / "frozen-source", INTEGRATED_V1_BASE)
        candidate = prepare_round(work / "tiled-source")
        allowed, control = ROUND_DIFF, "tagged round"
    elif variant == "batch-next":
        from prepare_batch_next import prepare as prepare_batch_next
        reference = prepare_round(work / "frozen-source")
        candidate = prepare_batch_next(work / "tiled-source")
        allowed, control = BAT_DIFF, "qualified tiled round, original BAT"
    else:
        raise ValueError(f"unknown gate variant {variant!r}")
    for tree in (reference, candidate):
        seed_only_fixture(tree)
    old, new = (source_inventory(tree.parent) for tree in (reference, candidate))
    changed = {p for p in old.keys() | new.keys() if old.get(p) != new.get(p)}
    if changed != allowed:
        raise ValueError(f"unexpected fixture source diff: {sorted(changed)}")
    manifest = {"variant": variant, "control": control, "reference_commit": INTEGRATED_V1_BASE,
                "frozen_tree_sha256": source_digest(reference.parent),
                "tiled_tree_sha256": source_digest(candidate.parent), "test_only": True,
                "changed_sources": {p: new[p].hex() for p in sorted(changed)}}
    if expected is not None:
        manifest["previous_round_gate"] = expected
    with (work / "SEED_GATE_INPUTS.json").open("x") as file:
        json.dump(manifest, file, indent=2)
        file.write("\n")
    return manifest


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("--variant", choices=("round", "batch-next"), default="round")
    p.add_argument("--round-result", type=Path)
    args = p.parse_args()
    print(json.dumps(assemble(args.work.resolve(), args.variant, args.round_result), indent=2))

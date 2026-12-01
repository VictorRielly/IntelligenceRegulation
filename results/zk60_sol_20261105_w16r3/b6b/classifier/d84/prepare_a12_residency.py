"""Stage compact A/H table residency separately from the D84 release checks."""

import argparse
import json
from pathlib import Path
import shutil
from tempfile import TemporaryDirectory

from prepare_batch_round import edit
from rehearse_revision2_speed import composed, extract_reviewed_speed, inventory, record_hash, require


METAL = "hashline/src/gpu/metal.rs"
ARGUMENT = "hashline/src/private_block/argument.rs"
PROTOCOL = "hashline/src/private_block/protocol.rs"


def apply_a12(work):
    edit(work / METAL, [
        ('''impl MetalCommit {
    /// **[A12] While the returned value lives''', '''fn register_resident_rows<'a>(pairs: &[(&'a [Fp], &Buffer)]) -> ResidentRows<'a> {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    let mut ids = Vec::with_capacity(pairs.len());
    RESIDENT.with(|r| {
        let mut r = r.borrow_mut();
        for (rows, data) in pairs {
            if !rows.is_empty() && data.length() >= std::mem::size_of_val(*rows) as u64 {
                let id = NEXT.fetch_add(1, Ordering::Relaxed);
                r.push((id, rows.as_ptr() as usize, rows.len(), (*data).clone()));
                ids.push(id);
            }
        }
    });
    ResidentRows { ids, _rows: std::marker::PhantomData, _here: std::marker::PhantomData }
}

struct CompactSlotRows<'a> {
    // Unregister before the two buffers can return to their pool.
    _registration: ResidentRows<'a>,
    _uploaded: [PBuf; 2],
}

impl MetalCommit {
    /// **[A12] While the returned value lives'''),
        ('''        static NEXT: AtomicU64 = AtomicU64::new(1);
        let mut ids = Vec::new();
        RESIDENT.with(|r| {
            let mut r = r.borrow_mut();
            for (rows, mc) in pairs {
                if let Some(d) = &mc.data {
                    if !rows.is_empty() && mc.rows * mc.n == rows.len() && d.length() >= std::mem::size_of_val(*rows) as u64 {
                        let id = NEXT.fetch_add(1, Ordering::Relaxed);
                        r.push((id, rows.as_ptr() as usize, rows.len(), (**d).clone()));
                        ids.push(id);
                    }
                }
            }
        });
        ResidentRows { ids, _rows: std::marker::PhantomData, _here: std::marker::PhantomData }''', '''        let data: Vec<_> = pairs.iter().filter_map(|&(rows, mc)| {
            let d = mc.data.as_ref()?;
            (mc.rows * mc.n == rows.len()).then_some((rows, &**d))
        }).collect();
        register_resident_rows(&data)'''),
        ('''impl MetalTables {
    /// [A12] (device builds''', '''impl MetalTables {
    /// Stage the exact slices read by the slot table builder, not the codewords.
    /// No entry becomes visible until both uploads have succeeded.
    pub(crate) fn resident_compact_inputs<'a>(a: &'a [Fp], h: &'a [Fp]) -> Result<Option<impl Sized + 'a>, String> {
        if !enabled() { return Ok(None); }
        if a.is_empty() || h.is_empty() { return Err("compact slot source is empty".into()); }
        let c = ctx()?;
        let uploaded = [upload(c, a)?, upload(c, h)?];
        let registration = register_resident_rows(&[(a, &*uploaded[0]), (h, &*uploaded[1])]);
        Ok(Some(CompactSlotRows { _registration: registration, _uploaded: uploaded }))
    }

    /// [A12] (device builds'''),
        ('''/// **[A12] the largest committed slice the table kernels map anew''', '''#[cfg(test)]
#[test]
#[ignore = "needs the guarded Metal slot; run alone with HL_GPU=1"]
fn a12_compact_upload_registration_drops_with_the_lease() {
    let a = vec![Fp::ONE; 16];
    let h = vec![Fp::new(7); 32];
    assert!(resident(&a).is_none() && resident(&h).is_none());
    {
        let _lease = MetalTables::resident_compact_inputs(&a, &h).unwrap().expect("Metal enabled");
        assert!(resident(&a).is_some() && resident(&h).is_some());
        assert!(resident(&a[1..]).is_none());
    }
    assert!(resident(&a).is_none() && resident(&h).is_none());
}

/// **[A12] the largest committed slice the table kernels map anew'''),
    ])

    edit(work / ARGUMENT, [
        ('''/// TEST ONLY ([A12]): per slot, the nanoseconds''', '''#[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
pub(super) fn resident_compact_rows<'a>(a: &'a [Fp], h: &'a [Fp]) -> Result<Option<impl Sized + 'a>, String> {
    if device_tables_mode() == DT_HOST { return Ok(None); }
    match crate::gpu::MetalTables::resident_compact_inputs(a, h) {
        Ok(lease) => Ok(lease),
        Err(err) if crate::gpu::required() => Err(format!("A12 compact slot sources: {err}")),
        Err(err) => {
            crate::gpu::declined("[ZK60-METAL A12] compact slot sources", &err);
            Ok(None)
        }
    }
}

/// TEST ONLY ([A12]): per slot, the nanoseconds'''),
    ])
    edit(work / PROTOCOL, [
        ('''        let _resident = a.as_ref().zip(h.as_ref()).map(|(a,h)| super::argument::resident_rows(a,h));''', '''        let _resident = a.as_ref().zip(h.as_ref()).map(|(a,h)| super::argument::resident_rows(a,h));
        // Borrow the exact ProverData slices. /2's one-use masks are separate
        // and are not reconstituted or uploaded by this residency lease.
        #[cfg(all(feature = "gpu-metal", not(feature = "gpu-cuda")))]
        let _compact_resident = if a_wide.is_some() && h_wide.is_some() {
            super::argument::resident_compact_rows(aw, hw)?
        } else { None };'''),
    ])


def prepare(work, commit, revision2):
    with TemporaryDirectory(prefix="a12-review-base-", dir=work.parent) as t:
        source, pin = extract_reviewed_speed(Path(t), commit)
        if revision2:
            composed(work, source, pin)
        else:
            shutil.copytree(source, work)
    before = inventory(work)
    apply_a12(work)
    after = inventory(work)
    delta = {k: v for k, v in after.items() if before.get(k) != v}
    require(set(before) == set(after) and set(delta) == {METAL, ARGUMENT, PROTOCOL}, "A12 residency-only stage")
    return {"scope": "Detached A12 residency source preparation, no GPU execution or proof claim", "base_commit": commit,
            "base_includes_revision2": revision2, "preflight_base_inventory_sha256": record_hash(before),
            "preflight_residency_inventory_sha256": record_hash(after), "changed_sources": delta}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("reviewed_speed_commit")
    p.add_argument("--with-revision2", action="store_true")
    args = p.parse_args()
    print(json.dumps(prepare(args.work.resolve(), args.reviewed_speed_commit, args.with_revision2), indent=2))

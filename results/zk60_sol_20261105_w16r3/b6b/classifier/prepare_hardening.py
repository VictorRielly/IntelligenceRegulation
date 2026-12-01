"""Prepare a detached caller-state and slot-mask hardening candidate.

No file used by the frozen development profile or the performance baseline
is changed. All Rust dependencies that share Fp or Transcript use the same
isolated copies so the patch can be compiled and tested as one candidate.
"""

import argparse
from pathlib import Path
import shutil
import subprocess

from overlay import HERE, NATIVE, REPO, WIRE, edit
from prepare_candidate import assemble


def relocate_dependencies(hashline):
    work = hashline.parent
    core, wide, wire = (work / x for x in ("zkp-core", "wide", "multiproof"))
    if not core.is_symlink() or core.resolve() != NATIVE / "zkp-core":
        raise ValueError("expected the assembler's source-census fixture link")
    core.unlink()
    core.mkdir()
    shutil.copytree(NATIVE / "zkp-core/src", core / "src")
    for name in ("Cargo.toml", "Cargo.lock"):
        shutil.copyfile(NATIVE / "zkp-core" / name, core / name)

    wide.mkdir()
    for name in ("wide_claim.rs", "row_fold.rs", "tests.rs"):
        shutil.copyfile(HERE.parent / name, wide / name)
    shutil.copytree(HERE.parent / "row_fold", wide / "row_fold")
    shutil.copytree(HERE.parent / "native", wide / "native")
    edit(wide / "native/Cargo.toml", [('"../../../../ops/zkp-mvp/gpu-metal/zkp-core"', '"../../zkp-core"')])
    edit(wide / "wide_claim.rs", [('"../../../ops/zkp-mvp/gpu-metal/zkp-core/src/field.rs"', '"../zkp-core/src/field.rs"')])

    shutil.copytree(WIRE, wire, ignore=shutil.ignore_patterns("target", "__pycache__"))
    edit(wire / "Cargo.toml", [
        ('"../../../../ops/zkp-mvp/gpu-metal/zkp-core"', '"../zkp-core"'),
        ('"../../../zk60_sol_20261105_w16r3/b6b/native"', '"../wide/native"'),
    ])
    edit(hashline / "Cargo.toml", [
        (f'"{NATIVE/"zkp-core"}"', '"../zkp-core"'),
        (f'"{HERE.parent/"native"}"', '"../wide/native"'),
        (f'"{WIRE}"', '"../multiproof"'),
    ])
    census = hashline / "src/private_block/hash_domain_tests.rs"
    census.write_text(census.read_text().replace(f"{NATIVE}/zkp-core", "../../../zkp-core"))
    return core, wide


def refuse_active_masker(core, wide):
    edit(core / "src/transcript.rs", [
        ('''    pub fn clone_state(tr: &Transcript) -> Transcript {
        assert!(tr.masker.is_none(), "transcript: clone_state with a masker installed");''',
         '''    pub fn clone_state(tr: &Transcript) -> Transcript {
        Self::try_clone_state(tr).expect("transcript: clone_state with a masker installed")
    }

    /// Fallible counterpart for a caller that must refuse while a round
    /// masker is active. Failure leaves the original completely unchanged.
    pub fn try_clone_state(tr: &Transcript) -> Option<Transcript> {
        if tr.masker.is_some() { return None; }'''),
        ('''        Transcript { state: tr.state, counter: tr.counter, masker: None, masked_rounds: Vec::new(), key: tr.key }''',
         '''        Some(Transcript { state: tr.state, counter: tr.counter, masker: None, masked_rounds: Vec::new(), key: tr.key })'''),
    ])
    native = wide / "row_fold/native"
    edit(wide / "row_fold/native.rs", [("    Terminal,\n    Allocation,", "    Terminal,\n    CallerState,\n    Allocation,")])
    driver = native / "tower.rs"
    body = driver.read_text()
    old = "let mut trial = Transcript::clone_state(outer);"
    if body.count(old) != 2:
        raise ValueError("exactly two attached prover/verifier entries must refuse an active masker")
    driver.write_text(body.replace(old, "let mut trial = Transcript::try_clone_state(outer).ok_or(Error::CallerState)?;"))
    edit(native / "source/tests.rs", [
        ("    let mut bad = proof.clone();", '''    struct Passthrough;
    impl zkp_core::transcript::RoundMask for Passthrough {
        fn mask_round(&mut self, sums: &[Fp2]) -> Vec<Fp2> { sums.to_vec() }
        fn note_challenge(&mut self, _: Fp2) {}
    }
    let mut active = Transcript::clone_state(&tr);
    active.set_masker(Box::new(Passthrough));
    let checkpoint = (active.state(), active.counter(), active.fs_key());
    assert!(matches!(tower.prove_attached(&claims, &mut active, &a, &h, &ntt, &mut coins), Err(Error::CallerState)));
    assert!(matches!(tower.verify_attached(&claims, &mut active, a.root(), h.root(), &proof, &ntt), Err(Error::CallerState)));
    assert_eq!((active.state(), active.counter(), active.fs_key()), checkpoint);
    assert!(active.take_masker().0.is_some());
    assert!(Transcript::try_clone_state(&active).is_some());

    let mut bad = proof.clone();'''),
    ])


def separate_slot_masks(hashline, wide):
    native_src = wide / "row_fold/native/source.rs"
    edit(native_src, [
        ("    fn eval_claims(self, source: &[ZClaim])", '''    /// Compact preparation with no materialised legacy mask rows. The same
    /// two field words are drawn per site, then the same compact cells are
    /// packed in the same order as prepare_prover.
    pub fn prepare_data_and_site_masks(
        self,
        native_data: &[Fp],
        coins: &mut Coins,
    ) -> Result<(Vec<Fp>, Vec<Fp2>), Error> {
        if native_data.len() != self.original_words { return Err(Error::Geometry); }
        let masks: Vec<_> = (0..self.wide.eval_sites).map(|_| [coins.base(), coins.base()]).collect();
        let packed = self.wide.pack_owned(native_data.to_vec(), &masks, || coins.base())?;
        Ok((packed, masks.into_iter().map(|[a, b]| Fp2::new(a,b)).collect()))
    }

    fn eval_claims(self, source: &[ZClaim])'''),
    ])
    with (wide / "row_fold/native/source/tests.rs").open("a") as tests:
        tests.write('''

#[test]
fn compact_preparation_preserves_packed_words_and_draw_order() {
    let plan = SourceSchedule::new(2, 4, 3, 3).unwrap();
    let mut old_data = (0..48).map(|i| Fp::new(1 + i)).collect::<Vec<_>>();
    let mut old_coins = Coins(zkp_core::rng::ZkRng::new(19, b"compact-mask-parity-test"));
    let mut compact_coins = Coins(zkp_core::rng::ZkRng::new(19, b"compact-mask-parity-test"));
    let (new, masks) = plan.prepare_data_and_site_masks(&old_data[..16], &mut compact_coins).unwrap();
    let old = plan.prepare_prover(&mut old_data, &mut old_coins).unwrap();
    assert_eq!(old, new);
    assert_eq!(old_coins.extension(), compact_coins.extension());
    assert_eq!(masks.len(), 3);
    for (i, m) in masks.iter().enumerate() {
        assert_eq!(&old_data[16+8*i..20+8*i], &[m.c0; 4]);
        assert_eq!(&old_data[20+8*i..24+8*i], &[m.c1; 4]);
    }
}
''')
    pb = hashline / "src/private_block"
    edit(pb / "block_compact.rs", [
        ("    scratch: Vec<Fp>,", "    data: Vec<Fp>,\n    masks: super::argument::CompactSlotMasks,"),
        ("pub(super) fn new(lay: &Layout, mut scratch: Vec<Fp>", "pub(super) fn new(lay: &Layout, mut data: Vec<Fp>"),
        ("        let data = schedules(lay)?[usize::from(is_h)].prepare_prover(&mut scratch, &mut coins).map_err(err)?;",
         '''        let mask_base = if is_h { lay.h_mask_base } else { lay.a_mask_base };
        data.truncate(mask_base * lay.n());
        let (packed, masks) = schedules(lay)?[usize::from(is_h)]
            .prepare_data_and_site_masks(&data, &mut coins).map_err(err)?;'''),
        ("g.commit_h_owned(data, ntt, &mut coins)", "g.commit_h_owned(packed, ntt, &mut coins)"),
        ("g.commit_a_owned(data, ntt, &mut coins)", "g.commit_a_owned(packed, ntt, &mut coins)"),
        ('''        Ok(Self { scratch, commitment })
    }
    pub(super) fn words(&self) -> &[Fp] { &self.scratch }''', '''        Ok(Self { data, masks: super::argument::CompactSlotMasks::new(mask_base, masks), commitment })
    }
    pub(super) fn data_words(&self) -> &[Fp] { &self.data }
    pub(super) fn slot_masks(&self) -> &super::argument::CompactSlotMasks { &self.masks }'''),
        ("self.scratch.capacity()*8 + self.commitment.owned_host_bytes()", "self.data.capacity()*8 + self.masks.host_bytes() + self.commitment.owned_host_bytes()"),
    ])
    edit(pb / "argument.rs", [
        ("pub(crate) struct ProverData<'a> {", '''/// Only the extension-round slot evaluator can read these mask scalars.
/// They never appear in any `ProverData.data` slice or legacy PCS input.
pub(super) struct CompactSlotMasks {
    first_row: usize,
    pairs: Vec<(Fp2, std::cell::Cell<bool>)>,
}

impl CompactSlotMasks {
    pub(super) fn new(first_row: usize, masks: Vec<Fp2>) -> Self {
        Self { first_row, pairs: masks.into_iter().map(|v| (v, std::cell::Cell::new(false))).collect() }
    }

    pub(super) fn host_bytes(&self) -> usize {
        self.pairs.capacity() * std::mem::size_of::<(Fp2, std::cell::Cell<bool>)>()
    }

    fn consume(&self, row: usize) -> Result<Fp2, String> {
        let (value, used) = row.checked_sub(self.first_row).filter(|r| r % 2 == 0)
            .and_then(|r| self.pairs.get(r / 2)).ok_or("invalid compact slot mask site")?;
        if used.replace(true) { return Err("duplicate compact slot mask site".into()); }
        Ok(*value)
    }

    fn finish(&self) -> Result<(), String> {
        if self.pairs.iter().any(|(_, used)| !used.get()) { return Err("missing compact slot mask site".into()); }
        Ok(())
    }
}

pub(crate) struct ProverData<'a> {'''),
        ("run_slot_with(side, acc, def, tr, None)", "run_slot_with(side, acc, def, tr, None, None)"),
        ("mut fold_cache: Option<&mut FoldCache>) -> Result<(), String> {",
         "mut fold_cache: Option<&mut FoldCache>, compact: Option<[&CompactSlotMasks; 2]>) -> Result<(), String> {"),
        ('''                    let exts: Vec<Fp2> = if crate::zk::host_fast_w2_on() {''',
         '''                    let exts: Vec<Fp2> = if let Some([a, h]) = compact {
                        // Evaluating a constant mask row at any tail gives its
                        // scalar: the equality weights sum to exactly one.
                        // I/O endpoints still read their original mask rows.
                        def.tabs.iter().zip(&tails).map(|(tab, tail)| match (tab, tail) {
                            (Tab::Priv(p), Some(_)) if p.cm == Cm::A => a.consume(p.mask_row),
                            (Tab::Priv(p), Some(_)) if p.cm == Cm::H => h.consume(p.mask_row),
                            (Tab::Priv(p), Some(point)) => Ok(mask_eval_eq(&sh, p, pd.data[p.cm as usize], &eq_table_msb(point))),
                            _ => Ok(Fp2::ZERO),
                        }).collect::<Result<_, String>>()?
                    } else if crate::zk::host_fast_w2_on() {'''),
        ('''                    prev.push(e);
                }
            });''', '''                    prev.push(e);
                }
                Ok::<(), String>(())
            })?;'''),
        ('''pub(crate) fn argument_with(side: &mut Side, ctx: &Ctx, tr: &mut Transcript, ph: &mut super::timing::Phases, checked: Option<&super::protocol::CheckedPublic<'_>>) -> Result<Acc, String> {
    let mut acc''', '''pub(crate) fn argument_with(side: &mut Side, ctx: &Ctx, tr: &mut Transcript, ph: &mut super::timing::Phases, checked: Option<&super::protocol::CheckedPublic<'_>>) -> Result<Acc, String> {
    argument_with_inner(side, ctx, tr, ph, checked, None)
}

pub(super) fn argument_with_compact_masks(side: &mut Side, ctx: &Ctx, tr: &mut Transcript, ph: &mut super::timing::Phases,
    checked: Option<&super::protocol::CheckedPublic<'_>>, compact: [&CompactSlotMasks; 2]) -> Result<Acc, String> {
    if !matches!(side, Side::Prove { .. }) || !super::block_compact::enabled(ctx.lay.shape()) {
        return Err("compact slot mask caller mismatch".into());
    }
    argument_with_inner(side, ctx, tr, ph, checked, Some(compact))
}

fn argument_with_inner(side: &mut Side, ctx: &Ctx, tr: &mut Transcript, ph: &mut super::timing::Phases,
    checked: Option<&super::protocol::CheckedPublic<'_>>, compact: Option<[&CompactSlotMasks; 2]>) -> Result<Acc, String> {
    let mut acc'''),
        ("run_slot_with(side, &mut acc, def, tr, Some(&mut fold_cache))?;", "run_slot_with(side, &mut acc, def, tr, Some(&mut fold_cache), compact)?;"),
        ("    let hosts = std::mem::take(&mut acc.host_fs);", '''    if let Some([a, h]) = compact { a.finish()?; h.finish()?; }
    let hosts = std::mem::take(&mut acc.host_fs);'''),
        ("    #[test]\n    fn host_fast_m4_h5_priv_table_fill_and_fold_cache_edges()", '''    #[test]
    fn compact_slot_mask_equals_legacy_constant_and_is_read_exactly_once() {
        let sh = Shape::toy();
        let n = 1 << row_log(&sh, Cm::A);
        let p = Priv { cm: Cm::A, slices: vec![(2, Fp2::ONE)], log: 1, coords: vec![Coord::Rho(0)], mask_row: 2, ext_round: 0 };
        let mask = Fp2::new(Fp::new(21), Fp::new(37));
        let mut rows = vec![Fp::ZERO; 4*n];
        rows[2*n..3*n].fill(mask.c0);
        rows[3*n..].fill(mask.c1);
        let point = [Fp2::new(Fp::new(11), Fp::new(19))];
        let expected = mask_eval_eq(&sh, &p, &rows, &eq_table_msb(&point));
        let opaque = CompactSlotMasks::new(2, vec![mask]);
        assert!(opaque.consume(0).is_err());
        assert!(opaque.consume(3).is_err());
        assert!(opaque.finish().is_err());
        assert_eq!(opaque.consume(2).unwrap(), expected);
        assert!(opaque.consume(2).is_err());
        opaque.finish().unwrap();
    }

    #[test]
    fn host_fast_m4_h5_priv_table_fill_and_fold_cache_edges()'''),
    ])
    edit(pb / "protocol.rs", [
        ("{ c.words() } else { &a", "{ c.data_words() } else { &a"),
        ("{ c.words() } else { &h", "{ c.data_words() } else { &h"),
        ("        super::argument::argument_with(&mut side, &ctx, tr, ph, hints.checked.filter(|_| registry_record_on()))?",
         '''        let checked = hints.checked.filter(|_| registry_record_on());
        if let (Some(a), Some(h)) = (&a_wide, &h_wide) {
            super::argument::argument_with_compact_masks(&mut side, &ctx, tr, ph, checked, [a.slot_masks(), h.slot_masks()])?
        } else {
            super::argument::argument_with(&mut side, &ctx, tr, ph, checked)?
        }'''),
    ])


def allow_zero_tower_draws(wide):
    # Opt-in from the verifier's profile, never a flag decoded from a proof.
    # The existing /1 uses strict draws. Native slots and site coefficients
    # keep all their existing checks in both revisions.
    edit(wide / "row_fold.rs", [
        ("    targets: Fp2,\n    terms: Vec<Weighted<'a>>,", "    targets: Fp2,\n    terms: Vec<Weighted<'a>>,\n    allow_zero: bool,"),
        ('''        if a.is_empty() || h.is_empty() {''', '''        Self::with_zero_policy(union, a, h, false)
    }

    fn with_zero_policy(
        union: RowUnion,
        a: &[Published<'a>],
        h: &[Published<'a>],
        allow_zero: bool,
    ) -> Result<Self, FoldError> {
        if a.is_empty() || h.is_empty() {'''),
        ("if p.weight.is_zero() {", "if !allow_zero && p.weight.is_zero() {"),
        ("            targets,\n            terms,", "            targets,\n            terms,\n            allow_zero,"),
        ("if epsilon.is_zero() {", "if !batch.allow_zero && epsilon.is_zero() {"),
    ])
    native = wide / "row_fold/native"
    edit(native / "tests.rs", [
        ("        targets: Fp2::ZERO,\n        terms: vec![],\n    };",
         "        targets: Fp2::ZERO,\n        terms: vec![],\n        allow_zero: false,\n    };"),
    ])
    edit(native / "bat.rs", [
        ("    pub(super) transcript: Transcript,", "    pub(super) transcript: Transcript,\n    pub(super) allow_zero: bool,"),
        ("fn nonzero(tr: &mut Transcript)", "fn draw_field(tr: &mut Transcript, allow_zero: bool)"),
        ("if w.is_zero() {", "if !allow_zero && w.is_zero() {"),
        ("    generators: &[GeneratorTarget],\n) -> Result<Draws, Error>",
         "    generators: &[GeneratorTarget],\n    allow_zero: bool,\n) -> Result<Draws, Error>"),
        ("let scalar = nonzero(tr)?;", "let scalar = draw_field(tr, allow_zero)?;"),
        ("let a = nonzero(tr)?;", "let a = draw_field(tr, allow_zero)?;"),
        ("let u = nonzero(tr)?;", "let u = draw_field(tr, allow_zero)?;"),
        ("            &self.generators,\n        )?;", "            &self.generators,\n            self.batch.allow_zero,\n        )?;"),
        ("            transcript: tr,", "            transcript: tr,\n            allow_zero: self.batch.allow_zero,"),
    ])
    edit(native / "source.rs", [
        ("        let key = tr.fs_key().ok_or(Error::Geometry)?;", '''        self.bind_with_zero_policy(tr, a_root, h_root, false)
    }

    pub(super) fn bind_with_zero_policy(
        &self, tr: &mut Transcript, a_root: Digest, h_root: Digest, allow_zero: bool,
    ) -> Result<BoundClaims<'_>, Error> {
        let key = tr.fs_key().ok_or(Error::Geometry)?;'''),
        ("publications(&self.a, &self.values[0], tr)?", "publications(&self.a, &self.values[0], tr, allow_zero)?"),
        ("publications(&self.h, &self.values[1], tr)?", "publications(&self.h, &self.values[1], tr, allow_zero)?"),
        ("Batch::new(self.union, &a, &h)?", "Batch::with_zero_policy(self.union, &a, &h, allow_zero)?"),
        ("    tr: &mut Transcript,\n) -> Result<Vec<Published<'a>>, Error>",
         "    tr: &mut Transcript,\n    allow_zero: bool,\n) -> Result<Vec<Published<'a>>, Error>"),
        ("weight: bat::nonzero(tr)?,", "weight: bat::draw_field(tr, allow_zero)?,"),
    ])
    edit(native / "tower.rs", [
        ("let epsilon = bat::nonzero(tr)?;", "let epsilon = bat::draw_field(tr, batch.allow_zero)?;"),
        ("let lambda = bat::nonzero(&mut tr)?;", "let lambda = bat::draw_field(&mut tr, batch.allow_zero)?;"),
        ("            &generators,\n        )?;", "            &generators,\n            batch.allow_zero,\n        )?;"),
        ("            transcript: tr,", "            transcript: tr,\n            allow_zero: batch.allow_zero,"),
        ("    third: Transition,\n}", "    third: Transition,\n    allow_zero: bool,\n}"),
        ("            third,\n        })", "            third,\n            allow_zero: false,\n        })"),
        ("    pub fn source_geometry(&self) -> &Geometry {", '''    /// For a separately named revision whose per-attempt allowance includes
    /// degenerate tower draws. The default keeps the /1 refusal policy.
    pub fn allow_zero_draws(mut self) -> Self {
        self.allow_zero = true;
        self
    }

    pub fn source_geometry(&self) -> &Geometry {'''),
        ("let bound = claims.bind(&mut trial, a.root(), h.root())?;",
         "let bound = claims.bind_with_zero_policy(&mut trial, a.root(), h.root(), self.allow_zero)?;"),
        ("let bound = claims.bind(&mut trial, a_root, h_root)?;",
         "let bound = claims.bind_with_zero_policy(&mut trial, a_root, h_root, self.allow_zero)?;"),
    ])
    edit(wide / "row_fold/tests.rs", [
        ("#[test]\nfn first_fold_admission_requires_every_site_and_the_terminal_h_balance()", '''#[test]
fn only_opt_in_first_fold_continues_past_a_zero_draw() {
    fixture(|_, source, mask, union, aa, hh| {
        let a0 = aa.iter().map(|p| Published { weight: Fp2::ZERO, ..*p }).collect::<Vec<_>>();
        let h0 = hh.iter().map(|p| Published { weight: Fp2::ZERO, ..*p }).collect::<Vec<_>>();
        assert!(matches!(Batch::new(union, &a0, &h0), Err(FoldError::DegenerateChallenge)));
        let batch = Batch::with_zero_policy(union, &a0, &h0, true).unwrap();
        assert_eq!(batch.targets, Fp2::ZERO);
        let zero = || Scripted { force_zero: true, ..Scripted::new() };
        let mut prover = zero();
        let (p0, s0, carry0) = prove(&batch, POLICY, source, roots(), mask, &mut prover).unwrap();
        let mut verifier = zero();
        let v0 = replay(&batch, POLICY, roots(), &p0, &mut verifier).unwrap();
        assert_eq!(s0, v0);
        assert_eq!(s0.epsilon, Fp2::ZERO);
        assert_eq!(s0.target, batch.evaluate_carry(&v0, &carry0.message, mask).unwrap());
        assert_eq!(prover.log, verifier.log);
        assert_eq!(prover.state, verifier.state);
    });
}

#[test]
fn first_fold_admission_requires_every_site_and_the_terminal_h_balance()'''),
    ])


def account_from_shapes(hashline):
    """Claude's transcript-neutral Part A. Leave the /1 count untouched."""
    proposal = REPO / "results/zk60_claude_size_20261129/W16B6B_ACCOUNTING_PROPOSED.patch"
    patch = proposal.read_text()
    anchor = "--- a/results/zk60_sol_20261105_w16r3/b6b/classifier/"
    _, a, _ = patch.split(anchor)
    if not a.startswith("block_compact.rs\n"):
        raise ValueError("accounting Part A must be limited to block_compact.rs")
    part_a = (anchor + a).encode()
    dest = hashline / "src/private_block"
    subprocess.run(["git", "apply", "--check", "-p5", "-"], input=part_a, cwd=dest, check=True)
    subprocess.run(["git", "apply", "-p5", "-"], input=part_a, cwd=dest, check=True)


def prepare(work, pending=False, integrated_base=None):
    if integrated_base is None:
        hashline = assemble(work)
        core, wide = relocate_dependencies(hashline)
    else:
        from integrated_base import materialize
        hashline = materialize(work, integrated_base)
        core, wide = (hashline.parent / name for name in ("zkp-core", "wide"))
    refuse_active_masker(core, wide)
    separate_slot_masks(hashline, wide)
    if pending:
        allow_zero_tower_draws(wide)
        account_from_shapes(hashline)
    return hashline


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("work", type=Path)
    ap.add_argument("--pending", action="store_true", help="also stage the zero-draw policy and accounting Part A")
    args = ap.parse_args()
    print(prepare(args.work, args.pending))

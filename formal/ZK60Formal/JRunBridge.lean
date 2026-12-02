/-
D63 for profile J (`w16b6j-dev-v1`), lane J7, MILESTONE 2, part 1: **the run–block bridge `hBr`**, J's block stage
of J1's run predicate (`JRunAccept.lean`, `blockStep`) instantiated with J6's executable block verifier
(`JBlockVerify.lean`, `jBlockVerify`) and J5's block tower (`B6bTowerExec.lean`, `towerVerify`), and proved to be
`jBlockVerify` on the run's transcript, records included.

Read 2026-12-02 at head 5603d9dc3 (paths relative to `ops/zkp-mvp/gpu-metal/`; `pb/` = `hashline/src/private_block/`;
nothing there is changed):
* `pb/token_io/classify_joint_run.rs:59-82` (the block loop: `BlockFrame::decode` at `position_tag(tr)`, the two
  `pb-run-*` absorbs, `verify_core_joint` on the SAME `tr` with the census handle `run.stage(Stage::Block(k))`, the
  trailer);
* `pb/protocol.rs:4474-4480`, `:4493-4565` (`verify_core_joint`, `verify_core_inner`'s compact branch, as J1 and J6
  read them; the tower wire's decode `:4561`, `block_compact::verify` `:4563`), `pb/block_compact.rs:134-152`
  (`claims`, `verify`), `wide/row_fold/native/tower.rs:858-901` (`verify_attached`: bind on the clone, the rungs, the
  terminal absorb `:898`);
* `pb/argument.rs:2361-2372` (`io.record` `:2368`, `build_claim` `:2370`), `pb/joint_boundary.rs:425-445` (`StageIo::record`: the census records of a block ARE
  the records its slot loop makes, pushed through the block's own stage handle).

**The instance** (`jSig`, `jBlockSteps`, `jBlockTower`). The run transcript is the executable `Tr`; a decoded frame
is J6's `(Core, compact opening bytes)`; every component of J1's `BlockSteps` is the matching piece of J6's
`jBlockVerify` (`absorbSource`, `M`, `β`, `γ`, `α`, `jSlotsLoop` with its census records, the functional count and
`M`'s test, `finish_claims`, the source-claim checks); the block tower is J5's `towerVerify` cut at J1's
`TowerIface` seams (bind on the clone, the rungs, the terminal absorb). Two modelling steps, each changing no verdict
and, on acceptance, no transcript:
* the tower wire's decode (`wire(lay)?.decode`, `protocol.rs:4561`) runs inside the rungs rather than before the
  bind; both are pure functions of the frame's bytes (J5's `towerVerify` decodes first: `jBlockTower_verify` proves
  the two orders give the same result);
* the compact opening's presence is checked in `pre` (as the Rust's pre-checks do, `protocol.rs:4516`) and the
  bytes are the tower's proof (`towerDecode` returns them).

**What is proved.**
* `jBlockTower_verify`: J1's `towerVerify` on the instance's tower is J5's `towerVerify` on J6's arguments.
* **`blockRun_jBlockVerify`**: every accepted block stage of the instance (`BlockRun`, `JRunTrace.lean`) is an
  accepting `jBlockVerify` of block `k` on the run's transcript after the `pb-run-*` absorbs, returning EXACTLY the
  census records the run pushed for block `k` and the run's next transcript.
* **`jBr_of_hdr`** (`hBr` discharged up to the block prover's header): if block `k`'s prover outputs the frame the
  run decoded and a header of `hdrLen k` operations (each within `L` bytes) whose replay from the fresh keyed
  transcript is the run's transcript at block `k` (`HdrOK`), then block `k` passes `JBlockAcc` and the records
  `jBlockVerify` returns are the run's: `jrun_knowledge`'s `hBr`.
* `jrun_knowledge_hdr`: `jrun_knowledge` on the instance with `hBr` replaced by `HdrOK`.

**The J7 kill line** (a run in which a block's records are not the run's) is NOT met: `blockRun_jBlockVerify` is its
negation on the instance.

**What `HdrOK` leaves** (milestone 3): building block `k`'s prover from the run prover as an oracle computation whose
header is the run's operations before block `k`: the run header, `bind_root`'s absorbs (the binding digest among
them), IN-C's operations, and for each earlier block the `pb-run-*` absorbs, J6's slot and `M` operations, the tower
bind's absorbs and draws and its terminal absorb (`absorbTerminal`, a digest of the tower's child transcript), all
replayed by queries. This is W16R2's `RtRun` (`RunTrVerify.lean`) for J, with IN-C's contract (W16R2's) and the
tower's child transcripts added.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.JRunSound

set_option autoImplicit false

namespace ZK60.J.Run

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)
open scoped ENNReal

/-! ## 1. The instance: J1's block stage with J6's block verifier -/

section Inst

/-- **J's run verifier's types, with the run transcript concrete**: `Tr`, J6's frame `(Core, compact bytes)`, W16R2's
sequential claims and accumulator, the LogUp challenges `(β, γ, α)`, the tower's bytes as its proof, the source
claims as J6's `srcEval` value with the A and H value lists, and a child state carrying the bind's outputs and the
terminal transcript. The stage segments, the block statement and J's own tower types stay abstract. -/
abbrev jSig (SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type) : Sig where
  TS := Tr
  Dig := Dig
  decDig := inferInstance
  Bytes := Bytes
  InSeg := InSeg
  OutSeg := OutSeg
  Frame := Core × Option (List UInt8)
  Blk := Blk
  SeqClaim := Block.ZClaim
  Chal := Fp2 × Fp2 × Fp2
  Acc := Acc
  TowerProof := List UInt8
  SrcClaims := SrcC × List Fp2 × List Fp2
  WideClaims := WideClaims
  JointProof := JointProof
  CS := SrcC × Dig × List Fp2 × Tr

variable (H : HIn → Dig) {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- The source-claim checks of `block_compact::claims` (`block_compact.rs:134-140`, `source.rs:204-206`): the trailing
LogUp identity split off, refused unless its value is zero and its parts point-free, then J6's `srcEval`; the A values
and the H values with the balance's zero. -/
def jSourceClaims (J : JParams SrcC FP) (ac hc : List Block.ZClaim) : Option (SrcC × List Fp2 × List Fp2) := do
  let (hs, bal) ← splitLast hc
  guard (balanceOk bal = true)
  let sc ← J.srcEval ac hs bal
  pure (sc, ac.map Block.ZClaim.value, hs.map Block.ZClaim.value ++ [Fp2.zero])

/-- **J1's `BlockSteps` from J6's block verifier**, block `k` with parameters `J k`. -/
def jBlockSteps (J : ℕ → JParams SrcC FP) :
    BlockSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof) where
  revision2 k := (J k).revision2
  pre k _ fr := (J k).P.preChecks.toBool && fr.2.isSome && legacyEmpty fr.1.aOpen && legacyEmpty fr.1.hOpen
    && (pathsDepth "M" (J k).P.maskPath 0 fr.1.maskOpen.columns).toBool && (J k).towerOk
  aRoot fr := fr.1.aRoot
  hRoot fr := fr.1.hRoot
  absorbA k fr t := some (absorbSource H t labA fr.1.aRoot (J k).srcA)
  absorbM fr t := t.absorb H labM fr.1.maskRoot.toList
  challenges t :=
    let b := t.challengeFp2 H
    let g := b.2.challengeFp2 H
    let a := g.2.challengeFp2 H
    (a.2, (b.1, g.1, a.1))
  absorbH k fr t := some (absorbSource H t labH fr.1.hRoot (J k).srcH)
  slots k _ fr ch t :=
    match jSlotsLoop H (J k).P k ch.1 ch.2.1 ch.2.2 [] 0 fr.1.slots {} [] t with
    | .ok (_, acc, ios, t') => some (t', ios, acc)
    | .error _ => none
  maskVerify k fr acc t :=
    if (acc.fs ++ acc.hostFs).length = (J k).P.nFunctionals then
      ((J k).P.maskVerify H fr.1.maskRoot (acc.fs ++ acc.hostFs) fr.1.maskOpen t).toOption
    else none
  finishClaims k acc := (acc.claims.a, acc.claims.h ++ [(J k).P.logupSumClaim], acc.claims.inp, acc.claims.out)
  towerDecode _ fr := fr.2
  sourceClaims k ac hc := jSourceClaims (J k) ac hc

/-- **J1's block tower from J5's `towerVerify`**, cut at `TowerIface`'s seams: the bind on the clone
(`bindBlock`), the rungs (the wire decode, the first rung's replay from the child digest, the later chain), the
terminal absorb. One tower for every block (`block_compact::verify` with the installed /2 geometry). -/
def jBlockTower (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) :
    ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8) where
  geom := ZK60.B6b.blockTowerV2
  bind outer roots cl :=
    (ZK60.B6b.TowerExec.bindBlock H cfg.kOpen outer roots.1 roots.2 cl.2.1 cl.2.2 cfg.allowZero).map
      fun r => (r.1, (cl.1, r.2.1, r.2.2, r.1))
  rungs cs roots bytes := do
    let (fp, tail) ← ZK60.B6b.TowerExec.decodeTower cfg.later ((first cs.1).decode roots.1 roots.2) bytes
    let b2 ← (first cs.1).replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later cs.2.1) cs.2.2.1 roots.1 roots.2 fp
    let terminal ← ZK60.B6b.TowerExec.laterChain H tags cfg.nttLog cfg.later ((first cs.1).w2Root fp) b2 tail
    pure (cs.1, cs.2.1, cs.2.2.1, terminal)
  absorbTerminal parent cs := ZK60.B6b.TowerExec.absorbTerminal H parent cs.2.2.2

/-- The instance's tower has the installed /2 geometry (J1's `Installed`, block half). -/
theorem jBlockTower_geom (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) :
    (jBlockTower H tags cfg first).geom = ZK60.B6b.blockTowerV2 := rfl

/-- **The instance's tower is J5's `towerVerify`** (the decode before or after the bind: the same result). -/
theorem jBlockTower_verify (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (a h : Dig)
    (sc : SrcC) (va vh : List Fp2) (bytes : List UInt8) (t : Tr) :
    ZK60.B6b.towerVerify (jBlockTower H tags cfg first) a h (sc, va, vh) bytes t
      = ZK60.B6b.TowerExec.towerVerify H tags cfg (first sc) t a h va vh bytes := by
  unfold ZK60.B6b.towerVerify ZK60.B6b.TowerIface.verify ZK60.B6b.TowerExec.towerVerify jBlockTower
  dsimp only
  cases hd : ZK60.B6b.TowerExec.decodeTower cfg.later ((first sc).decode a h) bytes with
  | none =>
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen t a h va vh cfg.allowZero with
    | none => simp
    | some r => simp [hd]
  | some d =>
    obtain ⟨fp, tail⟩ := d
    cases hb : ZK60.B6b.TowerExec.bindBlock H cfg.kOpen t a h va vh cfg.allowZero with
    | none => simp
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      cases hr : (first sc).replay (ZK60.B6b.TowerExec.context H cfg.kOpen cfg.later parent) ws a h fp with
      | none => simp [hd, hr]
      | some b2 =>
        cases hl : ZK60.B6b.TowerExec.laterChain H tags cfg.nttLog cfg.later ((first sc).w2Root fp) b2 tail with
        | none => simp [hd, hr, hl]
        | some term => simp [hd, hr, hl]

end Inst

/-! ## 2. An accepted block stage of the instance is `jBlockVerify` -/

section Refine

variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

theorem jb_toOption_ok {ε α : Type} {e : Except ε α} {a : α} (h : e = .ok a) : e.toOption = some a := by
  rw [h]
  rfl

/-- **Every accepted block stage of the instance is J6's `jBlockVerify`** of block `k` on the run's transcript after
the `pb-run-*` absorbs (`R.absorbStage k tr`), on the frame the run decoded, returning EXACTLY the census records the
run pushed for block `k` (`recs`) and the run's next transcript `tr'`. -/
theorem blockRun_jBlockVerify (H : HIn → Dig) (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg)
    (first : SrcC → FirstBlock FP) (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTower H tags cfg first) segs binding k tr c tr' c') :
    jBlockVerify H (J k) k Bk.fr.1 Bk.fr.2 (R.absorbStage k tr) = some (Bk.recs, tr') := by
  obtain ⟨htg, hcf, hfi⟩ := hJt k
  have hrev : (J k).revision2 = true := Bk.hrev
  have hpre := Bk.hpre
  simp only [jBlockSteps, Bool.and_eq_true, Option.isSome_iff_exists] at hpre
  obtain ⟨⟨⟨⟨⟨hpc, ⟨bytes, hbytes⟩⟩, hla⟩, hlh⟩, hpath⟩, htow⟩ := hpre
  -- the header
  have hA : Bk.tA = absorbSource H (R.absorbStage k tr) labA Bk.fr.1.aRoot (J k).srcA := by
    have h1 : some (absorbSource H (R.absorbStage k tr) labA Bk.fr.1.aRoot (J k).srcA) = some Bk.tA := Bk.hA
    exact (Option.some.inj h1).symm
  have hbga : jBga H (J k) Bk.fr.1 (R.absorbStage k tr) = (Bk.ch, Bk.tC) := by
    have hch := Bk.hch
    rw [hA] at hch
    exact congrArg Prod.swap hch
  have hH : Bk.tH = jHdr H (J k) Bk.fr.1 (R.absorbStage k tr) := by
    have h1 : some (absorbSource H Bk.tC labH Bk.fr.1.hRoot (J k).srcH) = some Bk.tH := Bk.hH
    unfold jHdr
    rw [hbga]
    exact (Option.some.inj h1).symm
  -- the slot loop
  have hsl := Bk.hslots
  simp only [jBlockSteps] at hsl
  obtain ⟨rs, hloop⟩ : ∃ rs, jSlotsLoop H (J k).P k Bk.ch.1 Bk.ch.2.1 Bk.ch.2.2 [] 0 Bk.fr.1.slots {} [] Bk.tH
      = .ok (rs, Bk.acc, Bk.recs, Bk.tS) := by
    split at hsl
    · rename_i rs acc ios t' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hsl
      obtain ⟨rfl, rfl, rfl⟩ := hsl
      exact ⟨rs, heq⟩
    · cases hsl
  have hjs : jBlockSlots H (J k) k Bk.fr.1 (R.absorbStage k tr) = .ok (Bk.ch, rs, Bk.acc, Bk.recs, Bk.tS) := by
    unfold jBlockSlots
    rw [hbga, ← hH]
    dsimp only
    rw [hloop]
  -- `M`
  have hm := Bk.hmask
  simp only [jBlockSteps] at hm
  have hcnt : (Bk.acc.fs ++ Bk.acc.hostFs).length = (J k).P.nFunctionals := by
    by_contra hn
    rw [List.length_append] at hn
    simp [hn] at hm
  simp only [hcnt, ↓reduceIte] at hm
  -- the tower
  have hbt : Bk.proof = bytes := by
    have := Bk.htd
    simp only [jBlockSteps] at this
    rw [hbytes] at this
    exact (Option.some.injEq _ _ ▸ this).symm
  have hsc := Bk.hsc
  simp only [jBlockSteps] at hsc
  have htw := Bk.htower
  have hleft := Bk.hleft
  simp only [jBlockSteps] at hleft
  have hts : towerStep H (J k) Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.acc.claims.a
      (Bk.acc.claims.h ++ [(J k).P.logupSumClaim]) bytes Bk.tM = some tr' := by
    unfold towerStep
    unfold jSourceClaims at hsc
    cases hsp : splitLast (Bk.acc.claims.h ++ [(J k).P.logupSumClaim]) with
    | none =>
      simp only [hsp, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at hsc
    | some p =>
      obtain ⟨hs, bal⟩ := p
      by_cases hbal : balanceOk bal = true
      · cases hev : (J k).srcEval Bk.acc.claims.a hs bal with
        | none => simp [hsp, hbal, hev] at hsc
        | some sc0 =>
          simp only [hsp, hbal, hev, Option.bind_eq_bind, Option.bind_some, guard_true, Option.pure_def] at hsc
          simp only [hbal, hev, guard_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          rw [htg, hcf, hfi, ← jBlockTower_verify H tags cfg first, ← hbt, Option.some.inj hsc]
          exact htw
      · simp [hsp, hbal] at hsc
  unfold jBlockVerify
  simp only [Option.bind_eq_bind, hrev, hpc, hbytes, hla, hlh, hpath, htow, jb_toOption_ok hjs, hcnt, hm, hts,
    hleft.1, hleft.2, List.isEmpty_nil, and_self, guard_true, Option.bind_some, Option.pure_def]

end Refine

/-! ## 3. `hBr` from the block prover's header -/

section Br

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- J's run of the instance at oracle `G`: the run's steps `R`, stages `I` and J's tower `JT` abstract, the block
stage J6's (`jBlockSteps`) with the one block tower (`jBlockTower`). -/
abbrev JTrace (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP) (l : ℕ)
    (segs : (QB L → Dig) → List Bytes) (G : QB L → Dig) :=
  ZK60.J.RunTrace (E G) (R G) (jBlockSteps (liftH G) J) (I G) (jBlockTower (liftH G) tags cfg first) (JT G) l (segs G)

/-- **Block `k`'s prover outputs the run's block `k`** (what `hBr` still needs): its core and compact bytes are the
frame the run decoded, its header has `hdrLen` operations within `L` bytes, and replays from the fresh keyed
transcript to the run's transcript at block `k` after the `pb-run-*` absorbs. -/
def HdrOK (key : Option Dig) (domain : List UInt8) (hdrLen : ℕ) (G : QB L → Dig) (o : JOut)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (k : ℕ) (tr : Tr)
    (fr : Core × Option (List UInt8)) : Prop :=
  o.2 = fr.1 ∧ o.1.2 = fr.2 ∧ o.1.1.length = hdrLen ∧ (∀ op ∈ o.1.1, op.len ≤ L)
    ∧ runOps (liftH G) (Tr.newKeyed (liftH G) domain key) o.1.1 = R.absorbStage k tr

/-- **`hBr` discharged up to the header.** On the instance, if every block's prover meets `HdrOK` against the run's
trace, block `k` passes J6's `JBlockAcc` and the records `jBlockVerify` returns are those the run pushed for block
`k`. -/
theorem jBr_of_hdr (key : Option Dig) (domain : List UInt8)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (bi : ℕ → BlkInst K L SrcC FP S Lay) (hjp : ∀ k, (bi k).jp = J k)
    (hHdr : ∀ G (T : JTrace E R I JT J tags cfg first l segs G) k (hk : k < blocks),
      HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr) :
    ∀ G (T : JTrace E R I JT J tags cfg first l segs G) k (hk : k < blocks),
      BAcc key domain k (bi k) G ∧ ∀ ios t', jBlockVerify (liftH G) (bi k).jp k ((bi k).A.run G).2
        ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1)
          = some (ios, t') → ios = (T.blk k hk).recs := by
  intro G T k hk
  obtain ⟨h2, hb, hlen, hfit, hrun⟩ := hHdr G T k hk
  have hv := blockRun_jBlockVerify (liftH G) J tags cfg first hJt (R G) (segs G) _ k _ _ _ _ (T.blk k hk)
  refine ⟨?_, fun ios t' h => ?_⟩
  · show JBlockAcc key domain (bi k).jp k (bi k).hdrLen G ((bi k).A.run G)
    refine ⟨hlen, hfit, (T.blk k hk).recs, (T.st (k + 1)).1, ?_⟩
    rw [hjp k, h2, hb, hrun]
    exact hv
  · rw [hjp k, h2, hb, hrun, hv] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

end Br

/-! ## 4. Run soundness on the instance, `hBr` replaced by the header -/

section RunHdr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`jrun_knowledge` on the instance** (J1's block stage = J6's `jBlockVerify`, one J5 block tower), with the
run–block bridge `hBr` DISCHARGED by `jBr_of_hdr` from the block provers' header (`HdrOK`). Every other hypothesis
is `jrun_knowledge`'s.
The conclusion includes the blocks' chaining `JChain` (slots 21 and 22; `jchain_planes`), at the added cost
`Σ_{k<26} εio k` (`hIO`, discharged by `jio_bound_run`, `JRunChain.lean`). -/
theorem jrun_knowledge_hdr (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
    (fams : List (ℕ × ℕ)) (hF : ZK60.Circuit.FamsOK fams) (hW : ZK60.Layout.W16Widths S fams) (h24 : S.h24 = true)
    (bi : ℕ → BlkInst K L SrcC FP S Lay) (hjp : ∀ k, (bi k).jp = J k)
    (hHdr : ∀ G (T : JTrace E R I JT J tags cfg first l segs G) k (hk : k < blocks),
      HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr)
    (hcsIO : ∀ G, RunAcc E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
        segs G → ∀ k < blocks, ∀ c,
      (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .inp c = ioSem U ev (X G) (2 * k + 1) c
        ∧ (bi k).csX (bcu key domain hs hL (bi k) G) (brt (bi k) G) .out c = ioSem U ev (X G) (2 * (k + 1)) c)
    (InSat OutSat : (QB L → Dig) → Prop)
    (εJ εIn εOut : ℝ≥0∞) (εfirst εlater εM εsc εrel εlk : ℕ → ℝ≥0∞)
    (hJ : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ ¬ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G) ≤ εJ)
    (hIn : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G ∧ ¬ InSat G) ≤ εIn)
    (hOut : prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l segs
        U ev X G ∧ ¬ OutSat G) ≤ εOut)
    (hFirst : ∀ k < blocks, prH (evFirst U key domain hs hL k (bi k)) ≤ εfirst k)
    (hLater : ∀ k < blocks, prH (evLater key domain k (bi k)) ≤ εlater k)
    (hM : ∀ k < blocks, prH (evM U key domain hs hL k (bi k)) ≤ εM k)
    (hSc : ∀ k < blocks, prH (evSc U key domain hs hL k (bi k)) ≤ εsc k)
    (hRel : ∀ k < blocks, prH (evRel U key domain hs hL k (bi k)) ≤ εrel k)
    (hLk : ∀ k < blocks, prH (evLk U key domain hs hL fams k (bi k)) ≤ εlk k)
    -- the chaining (slots 21 and 22): the blocks' common reading of J's planes, the IO slots' event
    (π : K → GF) (ix : Ct × Cw → ℕ) (εio : ℕ → ℝ≥0∞)
    (hIO : ∀ k < blocks, prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
      ∧ evIO U key domain hs hL π ix k (bi k) (X G) G) ≤ εio k) :
    prH (fun G : QB L → Dig => RunAcc E R (fun G => jBlockSteps (liftH G) J) I
        (fun G => jBlockTower (liftH G) tags cfg first) JT l segs G
        ∧ ¬ (CensusOK E R (fun G => jBlockSteps (liftH G) J) I (fun G => jBlockTower (liftH G) tags cfg first) JT l
          segs U ev X G ∧ InSat G ∧ OutSat G ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G)
          ∧ JChain key domain hs hL π ix bi X G))
      ≤ εJ + εIn + εOut
        + ∑ k ∈ Finset.range blocks, (εfirst k + εlater k + εM k + εsc k + εrel k + εlk k)
        + ∑ k ∈ Finset.range blocks, εio k :=
  jrun_knowledge U hU key domain hs hL E R (fun G => jBlockSteps (liftH G) J) I
    (fun G => jBlockTower (liftH G) tags cfg first) JT l segs ev X fams hF hW h24 bi
    (jBr_of_hdr key domain E R I JT J tags cfg first hJt l segs bi hjp hHdr) hcsIO InSat OutSat εJ εIn εOut εfirst
    εlater εM εsc εrel εlk hJ hIn hOut hFirst hLater hM hSc hRel hLk π ix εio hIO

end RunHdr

end ZK60.J.Run

/-
Profile J v2 (D109), the J7 bundle at S (ruling on FINDING J7b-2, option (a)), part 2: **the run–block bridge with
the later chain a parameter, and S's block tower as its instance**.

* **`blockRun_jBlockVerifyG`**: on J's run with the block tower `jBlockTowerG H lc tags cfg first`, every accepted
  block stage is `jBlockVerifyG H lc` of the stage's frame, returning exactly the stage's records (twin of
  `JRunBridge.blockRun_jBlockVerify`, which is its v1 instance);
* **`JcBrHG`** (the bridge `hBr` at an oracle family of later chains `LC`; at `LC := laterChain` it IS
  `BridgeH.Run.JcBrH`, `jcBrH_eqG`), `jcEvBG` (the six block events, `= BridgeH.Run.jcEvB` at v1, `jcEvB_eqG`);
* **`jBr_of_hdrG`**: `JcBrHG` from the block provers' headers (`HdrOK`), on J's run with the tower at `LC (liftH G)`
  and the oracle-indexed first rung `fH (liftH G)` (twin of `BridgeH.Br.jBr_of_hdrH`);
* at S: **`wireBlockTowerR_eqG`**, **`iBTL_eqG`**: S's block tower family `FamLJ.iBTL lr V` is `jBlockTowerG` at
  `laterChainR lr`, the tags `V.tags`, the configuration `jCfgV2 V.blockKey V.nttLog` and the first rung `firstS lr`
  (by `rfl`); **`jBr_of_hdrS`**: `jBr_of_hdrG` at `LC := laterChainR lr` on runs whose block tower is `iBTL lr V`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBVer`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVer
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Br
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FamLJ
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role BlockSrc FirstRungP)
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule laterChainR firstBlockR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH jcJpH JcBrH jcEvB)
open scoped ENNReal

/-! ## 1. An accepted block stage is `jBlockVerifyG` -/

section Refine

variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type}

/-- **Every accepted block stage at the tower `jBlockTowerG H lc …` is `jBlockVerifyG H lc`** of block `k` on the run's
transcript after the `pb-run-*` absorbs, returning EXACTLY the stage's records and next transcript. -/
theorem blockRun_jBlockVerifyG (H : HIn → Dig) (lc : LaterCh) (J : ℕ → JParams SrcC FP) (tags : Role → MTag)
    (cfg : BlockCfg) (first : SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg ∧ (J k).first = first)
    (R : RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)) (segs : List Bytes) (binding : Dig) (k : ℕ)
    (tr : Tr) (c : Census) (tr' : Tr) (c' : Census)
    (Bk : BlockRun R (jBlockSteps H J) (jBlockTowerG H lc tags cfg first) segs binding k tr c tr' c') :
    jBlockVerifyG H lc (J k) k Bk.fr.1 Bk.fr.2 (R.absorbStage k tr) = some (Bk.recs, tr') := by
  obtain ⟨htg, hcf, hfi⟩ := hJt k
  have hrev : (J k).revision2 = true := Bk.hrev
  have hpre := Bk.hpre
  simp only [jBlockSteps, Bool.and_eq_true, Option.isSome_iff_exists] at hpre
  obtain ⟨⟨⟨⟨⟨hpc, ⟨bytes, hbytes⟩⟩, hla⟩, hlh⟩, hpath⟩, htow⟩ := hpre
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
  have hm := Bk.hmask
  simp only [jBlockSteps] at hm
  have hcnt : (Bk.acc.fs ++ Bk.acc.hostFs).length = (J k).P.nFunctionals := by
    by_contra hn
    rw [List.length_append] at hn
    simp [hn] at hm
  simp only [hcnt, ↓reduceIte] at hm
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
  have hts : towerStepG H lc (J k) Bk.fr.1.aRoot Bk.fr.1.hRoot Bk.acc.claims.a
      (Bk.acc.claims.h ++ [(J k).P.logupSumClaim]) bytes Bk.tM = some tr' := by
    unfold towerStepG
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
          rw [htg, hcf, hfi, ← jBlockTowerG_verify H lc tags cfg first, ← hbt, Option.some.inj hsc]
          exact htw
      · simp [hsp, hbal] at hsc
  unfold jBlockVerifyG
  simp only [Option.bind_eq_bind, hrev, hpc, hbytes, hla, hlh, hpath, htow, jb_toOption_ok hjs, hcnt, hm, hts,
    hleft.1, hleft.2, List.isEmpty_nil, and_self, guard_true, Option.bind_some, Option.pure_def]

end Refine

/-! ## 2. The bridge at an oracle family of later chains -/

section Br

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (LC : (HIn → Dig) → LaterCh) (U : K) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes)
  (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- **The run–block bridge at the later chains `LC`** (`BridgeH.Run.JcBrH` with `BAccG`, `jBlockVerifyG`): on an
accepted run, block `k`'s prover passes J's block verifier at `LC (liftH G)` with the first rung `fH (liftH G)`, and the
records it returns are the run's. -/
def JcBrHG : Prop :=
  ∀ G (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
    BAccG LC key domain k (jcAtH (bi k) fH G) G ∧ ∀ ios t', jBlockVerifyG (liftH G) (LC (liftH G))
      (jcAtH (bi k) fH G).jp k ((bi k).A.run G).2 ((bi k).A.run G).1.2 (runOps (liftH G)
        (Tr.newKeyed (liftH G) domain key) ((bi k).A.run G).1.1) = some (ios, t') → ios = (T.blk k hk).recs

/-- **At `LC := laterChain` the bridge is `BridgeH.Run.JcBrH`.** -/
theorem jcBrH_eqG :
    JcBrH key domain E R B I BT JT l segs bi fH
      = JcBrHG ZK60.B6b.TowerExec.laterChain key domain E R B I BT JT l segs bi fH := rfl

/-- The six J6 block events of block `k` at the later chains `LC`, read at the oracle-indexed first rung. -/
def jcEvBG (fams : List (ℕ × ℕ)) (k : ℕ) (G : QB L → Dig) : Prop :=
  evFirstG LC U key domain hs hL k (jcAtH (bi k) fH G) G ∨ evLaterG LC key domain k (jcAtH (bi k) fH G) G
    ∨ evMG LC U key domain hs hL k (jcAtH (bi k) fH G) G ∨ evScG LC U key domain hs hL k (jcAtH (bi k) fH G) G
    ∨ evRelG LC U key domain hs hL k (jcAtH (bi k) fH G) G
    ∨ evLkG LC U key domain hs hL fams k (jcAtH (bi k) fH G) G

theorem jcEvB_eqG (fams : List (ℕ × ℕ)) (k : ℕ) (G : QB L → Dig) :
    jcEvB U key domain hs hL fams bi fH k G
      = jcEvBG ZK60.B6b.TowerExec.laterChain U key domain hs hL bi fH fams k G := rfl

end Br

section BrHdr

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP Bytes InSeg OutSeg Blk WideClaims JointProof : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **`JcBrHG` from the headers** (twin of `BridgeH.Br.jBr_of_hdrH`): on J's run with the block tower at the later
chain `LC (liftH G)` and the first rung `fH (liftH G)`, if every block's prover meets `HdrOK` against the run's trace,
block `k` passes `jBlockVerifyG` at `LC (liftH G)` and the records it returns are the run's. -/
theorem jBr_of_hdrG (LC : (HIn → Dig) → LaterCh) (key : Option Dig) (domain : List UInt8)
    (E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof))
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof)
    (J : ℕ → JParams SrcC FP) (tags : Role → MTag) (cfg : BlockCfg) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (hJt : ∀ k, (J k).tags = tags ∧ (J k).cfg = cfg) (l : ℕ) (segs : (QB L → Dig) → List Bytes)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (hjp : ∀ k, (bi k).jp = J k)
    (hHdr : ∀ G (T : ZK60.J.RunTrace (E G) (R G) (jBlockSteps (liftH G) J) (I G)
        (jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) (JT G) l (segs G)) k (hk : k < blocks),
      HdrOK key domain (bi k).hdrLen G ((bi k).A.run G) (R G) k (T.st k).1 (T.blk k hk).fr) :
    JcBrHG LC key domain E R (fun G => jBlockSteps (liftH G) J) I
      (fun G => jBlockTowerG (liftH G) (LC (liftH G)) tags cfg (fH (liftH G))) JT l segs bi fH := by
  intro G T k hk
  obtain ⟨h2, hb, hlen, hfit, hrun⟩ := hHdr G T k hk
  have hJt' : ∀ j, (jcJpH (J j) fH G).tags = tags ∧ (jcJpH (J j) fH G).cfg = cfg
      ∧ (jcJpH (J j) fH G).first = fH (liftH G) := fun j => ⟨(hJt j).1, (hJt j).2, rfl⟩
  have hv := blockRun_jBlockVerifyG (liftH G) (LC (liftH G)) (fun j => jcJpH (J j) fH G) tags cfg (fH (liftH G)) hJt'
    (R G) (segs G) _ k _ _ _ _ (T.blk k hk)
  have hjk : (jcAtH (bi k) fH G).jp = jcJpH (J k) fH G := by
    show jcJpH (bi k).jp fH G = jcJpH (J k) fH G
    rw [hjp k]
  refine ⟨?_, fun ios t' h => ?_⟩
  · show JBlockAccG LC key domain (jcAtH (bi k) fH G).jp k (bi k).hdrLen G ((bi k).A.run G)
    refine ⟨hlen, hfit, (T.blk k hk).recs, (T.st (k + 1)).1, ?_⟩
    rw [hjk, h2, hb, hrun]
    exact hv
  · rw [hjk, h2, hb, hrun, hv] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm

end BrHdr

/-! ## 3. S's block tower is the generic tower at `laterChainR` -/

section AtS

open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (wireBlockTowerR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (firstDecodeR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FamLJ (iBTL)

/-- **S's first rung at rule `lr`** (`LeafRuleRun.wireBlockTowerR`'s `first`). -/
def firstS {PB : Type} (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB) : BlockSrc → FirstBlock FirstRungP :=
  fun src => firstBlockR lr H V.tags (ZK60.Lib.SegmentRun.JHonest.TowerBackend.blockFirstGeometry V.blockKey V.nttLog)
    V.blockKey V.nttLog true src
    (firstDecodeR lr H V.tags (ZK60.Lib.SegmentRun.JHonest.TowerBackend.blockFirstGeometry V.blockKey V.nttLog))

/-- **S's wire block tower is the generic tower** at `laterChainR lr H`, `V.tags`, `jCfgV2 V.blockKey V.nttLog`,
`firstS lr H V`. -/
theorem wireBlockTowerR_eqG {PB : Type} (lr : LeafRule) (H : HIn → Dig) (V : PublicInstance PB) :
    wireBlockTowerR lr H V = jBlockTowerG H (laterChainR lr H) V.tags (jCfgV2 V.blockKey V.nttLog) (firstS lr H V) :=
  rfl

/-- **S's block tower family at the oracle** (`FamLJ.iBTL lr V`) is the generic tower at `laterChainR lr (liftH G)`. -/
theorem iBTL_eqG (lr : LeafRule) {L : ℕ} {PB : Type} {Vi : ZK60.Exec.StageV.IncV} {p : ZK60.ProtocolClassify.RtPart}
    (V : PublicInstance PB) (G : QB L → Dig) :
    iBTL (L := L) (Vi := Vi) (p := p) lr V G
      = jBlockTowerG (liftH G) (laterChainR lr (liftH G)) V.tags (jCfgV2 V.blockKey V.nttLog) (firstS lr (liftH G) V) :=
  rfl

end AtS

/-! ## 4. Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBVer.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBVer.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr

/-
Profile J v2 (D109), the S bundle's block premise `hBlkS`, part 4 (at S): **`SWBkT.TailPosT` at S's objects** from
the listing of the tower tail's record.

* **`roleK_ne_open`** (no pinned v2 tower tag key is the pinned first-opening key), **`auK_S`** (S's authenticator
  `auLeaf lrV2OC.oc` at S's tower tags asks only outside the forest's keys `KsT cfg.key cfg.P₀.blockKey`: the tag keys
  are neither the run key, `KeyTailS.twK_ne_key`, nor `K_open`);
* **`tailPosT_S`**: `TailPosT` at S's terminal twin (`auLeaf lrV2OC.oc`, the tags and configuration at `sJ`, the first
  rung `firstOCTA lrV2OC (cfg.pubAt s)`, S's forest roots `ForestJT.stT`, the tower root `JRootT.tower`), from
  `SWTlA.tailPosT_of`: S's first rung IS `jcFirstReplayOCT` at the pinned first-opening key (by definition).

Named premise (no conclusion): `hlist` (at every decoded tower wire and accepted bind, the tail's record's items begin
a listed chain of the tower root), a fact of the actual run discharged from the recording pass's record list. No
probability bound; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `TermPos`'s (the fresh transcript and one draw meet `PosOK` with no
counted position; failure control: the same log without the replay chain does not).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTlA
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWBkS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWTlS

open ZK60 ZK60.Sound ZK60.Exec ZK60.J ZK60.J.Run
open ZK60.B6b ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeysQ (AllQ allQ_mono KQ TagK RoleK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (AuOC auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBFa (AuK)
open ZK60.Lib.SegmentRun.JRunSoundClosure.KeyTailS (tailT hauS twK_ne_key)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWBkT (TailPosT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTlA (tailPosT_of)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJT (JRootT KsT stT towerDom towerDom_len)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Keys (jV2TowerTags jV1OpeningTranscript)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.J.Blk (jCfgV2)
open ZK60.Lib.SegmentRun.JHonest.TowerBackend (blockFirstGeometry)
open ZK60.Exec.Block (Core)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim (jcBindBlockOC jcContextOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC)

/-- **No pinned v2 tower tag key is the pinned first-opening key.** -/
theorem roleK_ne_open : ∀ k, RoleK jV2TowerTags k → k ≠ some jV1OpeningTranscript := by
  rintro k ⟨r, h⟩
  rcases h with rfl | rfl | rfl <;> cases r <;> decide

section AtS

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R)

/-- **S's authenticator at S's tower tags asks only outside the forest's keys.** -/
theorem auK_S (tags : Role → MTag) (ht : tags = cfg.P₀.towerTags) :
    AuK (KsT cfg.key cfg.P₀.blockKey) (auLeaf (lrV2OC (L := Lq)).oc) tags := by
  subst ht
  intro s root pos c
  refine allQ_mono (fun z hz hK => ?_) (hauS Lq cfg.P₀.towerTags s root pos c)
  rcases hK with h | h
  · exact twK_ne_key cfg z.1 (Or.inr hz) h
  · have hz' : RoleK jV2TowerTags z.1 := by
      rw [← cfg.hkeys.towerTags]
      exact hz
    exact roleK_ne_open z.1 hz' (by rw [h, cfg.hkeys.blockKey])

variable (hL : (startMsg cfg.domain).length ≤ Lq) (h64 : 64 ≤ Lq)
  {hinj : Function.Injective (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64)}
  {hst : ∀ c, decodeLink (stT cfg.key cfg.domain hL cfg.P₀.blockKey h64 c).2.1 = none}

/-- **`TailPosT` AT S'S OBJECTS** from the listing of the tower tail's record at the tower root. -/
theorem tailPosT_S (S : Steps (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq)) (G : QB Lq → Dig)
    (rep : List (JRootT × List (ItF (fun _ => false) (KsT cfg.key cfg.P₀.blockKey) Lq))) (sJ s : ClsStmt Hdr)
    (sc : BlockSrc × List Fp2 × List Fp2) (fr : Core × Option (List UInt8)) (tM : Tr)
    (hlist : ∀ d r, (jcDecTowerOC (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later
        ((firstOCTA lrV2OC (cfg.pubAt s)).dec sc.1 fr.1.aRoot fr.1.hRoot) (fr.2.getD [])).run G = some d →
      (jcBindBlockOC (L := Lq) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen tM fr.1.aRoot fr.1.hRoot
        sc.2.1 sc.2.2 (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).allowZero).run G = some r →
      ∃ hdsT, (JRootT.tower, hdsT) ∈ rep ∧
        (opItems 0 ((tailT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
          (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) sc.1
          ((jcContextOC (L := Lq) (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).kOpen
            (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog).later r.2.1).run G) r.2.2
          fr.1.aRoot fr.1.hRoot d).run G).2).map (NIt.std (some cfg.P₀.blockKey))
        <+: (hdsT.flatMap S.items).map (fun x => x.1.1)) :
    TailPosT (st := stT cfg.key cfg.domain hL cfg.P₀.blockKey h64) (hinj := hinj) (hst := hst) S G rep
      (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog)
      (firstOCTA lrV2OC (cfg.pubAt s)) sc fr tM :=
  tailPosT_of S G rep (auLeaf (lrV2OC (L := Lq)).oc) (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
    (cfg.pubAt s).tags (auK_S Lq cfg _ rfl) (auK_S Lq cfg _ rfl)
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s))
    (blockFirstGeometry (cfg.pubAt s).blockKey (cfg.pubAt s).nttLog) cfg.P₀.blockKey (cfg.pubAt s).nttLog true id
    (fun _ _ _ _ _ _ => rfl) (Or.inr rfl) JRootT.tower ((towerDom_len).trans_le (by omega)) rfl sc fr tM hlist

end AtS

/-! ## Non-vacuity -/

/-- The component's non-vacuity (gate convention): `TermPos`'s. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := TermPos.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := TermPos.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWTlS

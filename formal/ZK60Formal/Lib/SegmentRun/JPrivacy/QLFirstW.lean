/-
The shared query-log model of the honest prover, part 12: the block first rung's compact wire and the block tower's
verifier at any leaf rule.

The block tower prover encodes its first rung (`firstEncodeR`: the A and H openings packed by the retained frontier)
and then re-runs the block tower verifier on its own bytes (`towerVerifyR` with `firstBlockR`, whose decode is
`firstDecodeR`). Here, at any `QLTree.LeafOC lr L`, with run EQUAL to the leaf-generic twin under `liftH` on EVERY
input:

* **`firstEncodeOC`** (`firstEncodeR lr`; budget `firstWB bd G`: both frontier packs);
* **`firstDecodeOC`** (`firstDecodeR lr`; the same budget: both frontier expansions);
* **`towerVerifyOC`** (`towerVerifyR lr` at `firstBlockR lr`; budget `towerVB bd G C va vh`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): a first-rung geometry whose A and H check counts differ is refused by the
encoder and by the decoder with no query.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLFront
import ZK60Formal.Lib.SegmentRun.JPrivacy.QLJoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ZK60.Lib.SegmentRun.JPrivacy.QLFirstW

open ZK60 ZK60.Exec
open ZK60.J.Run
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.BlockFirstWire
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (LeafOC lrV2OC)
open ZK60.Lib.SegmentRun.JPrivacy.QLFront (expandOCR expandOCR_run expandOCR_bounded packOCR packOCR_run
  packOCR_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.QLAuth (laterChainOC laterChainOC_run laterChainOC_bounded chainB)
open ZK60.Lib.SegmentRun.JPrivacy.QLFirst (firstBlockReplayOC firstBlockReplayOC_run firstBlockReplayOC_bounded
  firstRepB)
open ZK60.Lib.SegmentRun.JPrivacy.QLJoint (absTermOC absTermOC_run absTermOC_bounded)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV2 towerVerifyR firstBlockR firstBlockReplayR laterChainR)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (packR expandR firstEncodeR firstDecodeR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPrim
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermRung
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermReplay
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Base (jcDecTowerOC jcDecTowerOC_run jcDecTowerOC_bounded)
open private geometry plainRecord foldBytes wellSized decodeHeader decodeTail
  from ZK60Formal.Lib.SegmentRun.JHonest.BlockFirstWire

variable {lr : LeafRule} {L : ℕ} (lo : LeafOC lr L)

/-! ## 1. The encoder -/

/-- Both frontier operations' budget: A's and H's opened columns, one leaf and one node level each. -/
def firstWB (bd : ℕ) (G : FirstGeo) : ℕ := (bd + G.a.codeLog) * G.a.checks + (bd + G.h.codeLog) * G.h.checks

/-- **`firstEncodeR lr` by queries**: the pure checks, then the A and H frontier packs (asked). -/
def firstEncodeOC (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (p : FirstRungP) :
    OC (QB L) Dig (Option (List UInt8)) :=
  jcOGuard (G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k) <|
  jcOGuard ((canon p.fold.maskSum && p.fold.rounds.all (fun (a,b) => canon a && canon b)) = true) <|
  jcOGuard ((p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h)) = true) <|
  jcOBind ((packOCR lo (tags G.a.role) (geometry G.a) aRoot
      (p.cols.flatMap fun o => plainRecord o.pos o.a)).bind fun r => .ret r.toOption) fun a =>
  jcOBind ((packOCR lo (tags G.h.role) (geometry G.h) hRoot
      (p.cols.flatMap fun o => plainRecord o.pos o.h)).bind fun r => .ret r.toOption) fun h =>
  jcOGuard (a.take (G.a.checks * 8) = h.take (G.a.checks * 8)) <|
  .ret (some (magic ++ p.w2Root.toList ++ foldBytes p.fold ++ a ++ h.drop (G.a.checks * 8)))

theorem firstEncodeOC_run (G0 : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (p : FirstRungP) :
    (firstEncodeOC lo tags G aRoot hRoot p).run G0 = firstEncodeR lr (liftH G0) tags G aRoot hRoot p := by
  unfold firstEncodeOC firstEncodeR
  by_cases g1 : G.a.checks = G.h.checks ∧ p.cols.length = G.a.checks ∧ p.fold.rounds.length = G.k
  swap
  · rw [jcOGuard_neg _ g1, jcOG_neg _ g1]
    rfl
  rw [jcOGuard_pos _ g1, jcOG_pos _ g1]
  by_cases g2 : (canon p.fold.maskSum && p.fold.rounds.all (fun (a,b) => canon a && canon b)) = true
  swap
  · rw [jcOGuard_neg _ g2, jcOG_neg _ g2]
    rfl
  rw [jcOGuard_pos _ g2, jcOG_pos _ g2]
  by_cases g3 : (p.cols.all (fun o => wellSized G.a o.pos o.a && wellSized G.h o.pos o.h)) = true
  swap
  · rw [jcOGuard_neg _ g3, jcOG_neg _ g3]
    rfl
  rw [jcOGuard_pos _ g3, jcOG_pos _ g3, jcOBind_run, OC.run_bind, packOCR_run]
  cases (packR lr (liftH G0) (tags G.a.role) (geometry G.a) aRoot
      (p.cols.flatMap fun o => plainRecord o.pos o.a)).toOption with
  | none => rfl
  | some a =>
    rw [jcRet_run, jcOB_some, jcOBind_run, OC.run_bind, packOCR_run]
    cases (packR lr (liftH G0) (tags G.h.role) (geometry G.h) hRoot
        (p.cols.flatMap fun o => plainRecord o.pos o.h)).toOption with
    | none => rfl
    | some h =>
      rw [jcRet_run, jcOB_some]
      dsimp only
      by_cases g4 : a.take (G.a.checks * 8) = h.take (G.a.checks * 8)
      · rw [jcOGuard_pos _ g4, jcRet_run]
        simp [g4]
      · rw [jcOGuard_neg _ g4, jcRet_run]
        simp [g4]

theorem firstEncodeOC_bounded (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (p : FirstRungP) :
    (firstEncodeOC lo tags G aRoot hRoot p).Bounded (firstWB lo.bd G) := by
  unfold firstEncodeOC firstWB
  refine jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => jcOGuard_bounded _ fun _ => ?_
  refine jcOBind_bounded (q := (lo.bd + G.a.codeLog) * G.a.checks + 0)
    (OC.Bounded.bind (packOCR_bounded lo _ _ _ _) fun _ => jcRetB _) fun a => ?_
  refine OC.Bounded.mono (q := (lo.bd + G.h.codeLog) * G.h.checks + 0)
    (jcOBind_bounded (OC.Bounded.bind (packOCR_bounded lo _ _ _ _) fun _ => jcRetB _) fun h =>
      jcOGuard_bounded _ fun _ => jcRetB _) (by omega)

/-! ## 2. The decoder -/

/-- **`firstDecodeR lr` by queries**: the pure header, the A and H frontier expansions (asked), the pure tail. -/
def firstDecodeOC (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    OC (QB L) Dig (Option FirstRungP) :=
  match decodeHeader G bytes with
  | none => .ret none
  | some (w2, f, header, ps, pA, pH) =>
    (expandOCR lo (tags G.a.role) (geometry G.a) aRoot (header ++ pA)).bind fun aRes =>
      match aRes.toOption with
      | none => .ret none
      | some a =>
        (expandOCR lo (tags G.h.role) (geometry G.h) hRoot (header ++ pH)).bind fun hRes =>
          match hRes.toOption with
          | none => .ret none
          | some h => .ret (decodeTail G w2 f ps a h)

theorem firstDecodeOC_run (G0 : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig)
    (bytes : List UInt8) :
    (firstDecodeOC lo tags G aRoot hRoot bytes).run G0 = firstDecodeR lr (liftH G0) tags G aRoot hRoot bytes := by
  unfold firstDecodeOC firstDecodeR decodeHeader decodeTail
  dsimp only [guard, Bind.bind, Option.bind, Pure.pure]
  by_cases hchk : G.a.checks = G.h.checks
  · rw [ite_eq_left hchk]; dsimp only
    cases rdTake 8 bytes with
    | none => rfl
    | some mr =>
      rcases mr with ⟨m, rest1⟩
      dsimp only
      by_cases hm : m = magic
      · rw [ite_eq_left hm]; dsimp only
        cases rdDig rest1 with
        | none => rfl
        | some wr =>
          rcases wr with ⟨w2, rest2⟩
          dsimp only
          cases rdFold G.k rest2 with
          | none => rfl
          | some fr =>
            rcases fr with ⟨f, rest3⟩
            dsimp only
            cases rdTake (G.a.checks * 8) rest3 with
            | none => rfl
            | some hr =>
              rcases hr with ⟨header, rest4⟩
              dsimp only
              cases rdMany (rdIndex G.a.cols) G.a.checks header with
              | none => rfl
              | some pr =>
                rcases pr with ⟨ps, noIndexRest⟩
                dsimp only
                by_cases hni : noIndexRest = []
                · rw [ite_eq_left hni]; dsimp only
                  cases rdTake (payloadExtent G.a ps) rest4 with
                  | none => rfl
                  | some pa =>
                    rcases pa with ⟨pA, rest5⟩
                    dsimp only
                    cases rdTake (payloadExtent G.h ps) rest5 with
                    | none => rfl
                    | some ph =>
                      rcases ph with ⟨pH, rest6⟩
                      dsimp only
                      by_cases hr6 : rest6 = []
                      · rw [ite_eq_left hr6]; dsimp only
                        rw [OC.run_bind, expandOCR_run]
                        cases (expandR lr (liftH G0) (tags G.a.role) (geometry G.a) aRoot (header ++ pA)).toOption with
                        | none => rfl
                        | some a =>
                          dsimp only
                          rw [OC.run_bind, expandOCR_run]
                          cases (expandR lr (liftH G0) (tags G.h.role) (geometry G.h) hRoot
                              (header ++ pH)).toOption with
                          | none => rfl
                          | some h => rfl
                      · rw [ite_eq_right hr6]; rfl
                · rw [ite_eq_right hni]; rfl
      · rw [ite_eq_right hm]; rfl
  · rw [ite_eq_right hchk]; rfl

theorem firstDecodeOC_bounded (tags : Role → MTag) (G : FirstGeo) (aRoot hRoot : Dig) (bytes : List UInt8) :
    (firstDecodeOC lo tags G aRoot hRoot bytes).Bounded (firstWB lo.bd G) := by
  unfold firstDecodeOC firstWB
  cases decodeHeader G bytes with
  | none => trivial
  | some x =>
    obtain ⟨w2, f, header, ps, pA, pH⟩ := x
    dsimp only
    refine OC.Bounded.bind (expandOCR_bounded lo _ _ _ _) fun aRes => ?_
    rcases aRes.toOption with _ | a
    · trivial
    · exact OC.Bounded.mono (q := (lo.bd + G.h.codeLog) * G.h.checks + 0)
        (OC.Bounded.bind (expandOCR_bounded lo _ _ _ _) fun hRes => by
          rcases hRes.toOption with _ | h <;> trivial) le_rfl

/-! ## 3. The block tower verifier the prover re-runs -/

/-- **`towerVerifyR lr` at `firstBlockR lr` by queries**: the wire decode (first decode asked), the bind, the anchor,
the first-rung replay, the later chain, the terminal absorb. -/
def towerVerifyOC (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc) (outer : Tr) (aRoot hRoot : Dig)
    (va vh : List Fp2) (bytes : List UInt8) : OC (QB L) Dig (Option Tr) :=
  jcOBind (jcDecTowerOC C.later (firstDecodeOC lo tags G aRoot hRoot) bytes) fun d =>
  jcOBind (jcBindBlockOC C.kOpen outer aRoot hRoot va vh C.allowZero) fun r =>
  (jcContextOC C.kOpen C.later r.2.1).bind fun cx =>
  jcOBind (firstBlockReplayOC lo tags G C.kOpen C.nttLog C.allowZero src cx r.2.2 aRoot hRoot d.1) fun b2 =>
  jcOBind (laterChainOC lo tags C.nttLog C.later d.1.w2Root b2 d.2) fun terminal =>
  (absTermOC r.1 terminal).bind fun t => .ret (some t)

theorem towerVerifyOC_run (G0 : QB L → Dig) (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc)
    (outer : Tr) (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (towerVerifyOC lo tags G C src outer aRoot hRoot va vh bytes).run G0
      = towerVerifyR lr (liftH G0) tags C
          (firstBlockR lr (liftH G0) tags G C.kOpen C.nttLog C.allowZero src (firstDecodeR lr (liftH G0) tags G))
          outer aRoot hRoot va vh bytes := by
  have hdec : (fun x => (firstDecodeOC lo tags G aRoot hRoot x).run G0) = firstDecodeR lr (liftH G0) tags G aRoot hRoot :=
    funext fun x => firstDecodeOC_run lo G0 tags G aRoot hRoot x
  unfold towerVerifyOC towerVerifyR
  dsimp only [firstBlockR]
  rw [jcOBind_run, jcDecTowerOC_run, hdec]
  cases decodeTower C.later (firstDecodeR lr (liftH G0) tags G aRoot hRoot) bytes with
  | none => rfl
  | some d =>
    obtain ⟨fp, tail⟩ := d
    rw [jcOB_some, jcOB_some]
    dsimp only
    rw [jcOBind_run, jcBindBlockOC_run]
    cases bindBlock (liftH G0) C.kOpen outer aRoot hRoot va vh C.allowZero with
    | none => rfl
    | some r =>
      obtain ⟨trial, parent, ws⟩ := r
      rw [jcOB_some, jcOB_some]
      dsimp only
      rw [OC.run_bind, jcContextOC_run, jcOBind_run, firstBlockReplayOC_run]
      cases firstBlockReplayR lr (liftH G0) tags G C.kOpen C.nttLog C.allowZero src
          (context (liftH G0) C.kOpen C.later parent) ws aRoot hRoot fp with
      | none => rfl
      | some b2 =>
        rw [jcOB_some, jcOB_some, jcOBind_run, laterChainOC_run]
        cases laterChainR lr (liftH G0) tags C.nttLog C.later fp.w2Root b2 tail with
        | none => rfl
        | some terminal =>
          rw [jcOB_some, jcOB_some, OC.run_bind, absTermOC_run]
          rfl

/-- **The block tower verifier's budget.** -/
def towerVB (bd : ℕ) (G : FirstGeo) (C : BlockCfg) (va vh : List Fp2) : ℕ :=
  firstWB bd G + ((8 + (va.length + vh.length)) + (4 + (firstRepB bd G + (chainB bd C.later + (2 + 0)))))

theorem towerVerifyOC_bounded (tags : Role → MTag) (G : FirstGeo) (C : BlockCfg) (src : BlockSrc) (outer : Tr)
    (aRoot hRoot : Dig) (va vh : List Fp2) (bytes : List UInt8) :
    (towerVerifyOC lo tags G C src outer aRoot hRoot va vh bytes).Bounded (towerVB lo.bd G C va vh) :=
  jcOBind_bounded (jcDecTowerOC_bounded C.later _ _ (firstDecodeOC_bounded lo tags G aRoot hRoot) bytes) fun d =>
    jcOBind_bounded (jcBindBlockOC_bounded (L := L) _ _ _ _ _ _ _) fun r =>
      OC.Bounded.bind (jcContextOC_bounded (L := L) _ _ _) fun cx =>
        jcOBind_bounded (firstBlockReplayOC_bounded lo _ _ _ _ _ _ _ _ _ _ _) fun b2 =>
          jcOBind_bounded (laterChainOC_bounded lo _ _ _ _ _ _) fun terminal =>
            OC.Bounded.bind (absTermOC_bounded _ _) fun _ => jcRetB _

/-! ## 4. Non-vacuity -/

/-- A first-rung geometry whose A and H check counts differ. -/
def ncSkewGeo : FirstGeo := ⟨⟨.a, 1, 2, 1, 1, 0⟩, ⟨.h, 1, 2, 1, 2, 0⟩, ⟨.w2, 1, 2, 1, 1, 0⟩⟩

/-- **Failure fixture**: with unequal A and H check counts the decoder refuses with no query, whatever the bytes. -/
theorem ncSkew_decode_refuses (tags : Role → MTag) (aRoot hRoot : Dig) (bytes : List UInt8) (G0 : QB 256 → Dig) :
    (firstDecodeOC (lrV2OC (L := 256)) tags ncSkewGeo aRoot hRoot bytes).run G0 = none := by
  rw [firstDecodeOC_run]
  unfold firstDecodeR
  rfl

/-- **Failure fixture**: and the encoder refuses with no query, whatever the rung. -/
theorem ncSkew_encode_refuses (tags : Role → MTag) (aRoot hRoot : Dig) (p : FirstRungP) (G0 : QB 256 → Dig) :
    (firstEncodeOC (lrV2OC (L := 256)) tags ncSkewGeo aRoot hRoot p).run G0 = none := by
  have hn : ¬ (ncSkewGeo.a.checks = ncSkewGeo.h.checks ∧ p.cols.length = ncSkewGeo.a.checks
      ∧ p.fold.rounds.length = ncSkewGeo.k) := fun h => absurd h.1 (by decide)
  unfold firstEncodeOC
  rw [jcOGuard_neg _ hn]
  rfl

noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := FirstGeo
  premises G := G.a.checks ≠ G.h.checks
  honestAccepts G := (∀ (tags : Role → MTag) (aRoot hRoot : Dig) (bytes : List UInt8) (G0 : QB 256 → Dig),
      (firstDecodeOC (lrV2OC (L := 256)) tags G aRoot hRoot bytes).run G0 = none)
    ∧ (∀ (tags : Role → MTag) (aRoot hRoot : Dig) (p : FirstRungP) (G0 : QB 256 → Dig),
      (firstEncodeOC (lrV2OC (L := 256)) tags G aRoot hRoot p).run G0 = none)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨ncSkewGeo, by show ncSkewGeo.a.checks ≠ ncSkewGeo.h.checks; decide, ncSkew_decode_refuses,
    ncSkew_encode_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.QLFirstW

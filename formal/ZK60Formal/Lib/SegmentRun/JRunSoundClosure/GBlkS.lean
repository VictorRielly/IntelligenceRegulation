/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C (the coordinator's ruling on the reduction lane's
FINDING 28, correction 28a): **the guarded block of OUT-C's twin and its account with no counted position**.

OUT-C's twin runs the 26 blocks of the recording pass guarded: a block whose frame operations exceed the cap, or whose
tower operations would, is not run in full; the twin then stops and pads (the loop, the padding and the final decode are
the next pieces). The guard is placed so that every operation the block asks is an operation it outputs:

* **`gBlk`**: before anything, the caller's flag `p1` and `|pre| ≤ nB j`; then the stage absorbs, the source part and the
  frame's operations; then the caller's flag `p2 sc` and `6 + |va| + |vh| ≤ nB j`; on success the terminal part and the
  tower operations, output `stage ++ (pre ++ tower)` and `true` (`jcBlkOC`'s value); on the second guard's failure the
  output is `stage ++ pre`, the transcript after the frame and `false`; on the first's, nothing is asked.
* **`gBlk_log_ok`**, **`gBlk_run_ok`**: with both guards passing at the realized source value, the guarded block has
  `jcBlkOC`'s log and value (`true`) (agreement on accepting runs, per block).
* `trpC_pin` (a triple's post-condition may name the computation's value at the oracle), `pfx_left`, `pfx_drop`,
  `tower_split`, `trpC_prj`.
* **`gBlk_trp`** (generic in the source and terminal parts): from a transcript at chain position `m` of `W`, if the
  block's output operations begin the rest of `W`, its log has NO counted position and the transcript after it is at
  position `m + |output|`. Premises: `hsrc` (the source part re-asks a prefix of the frame's operations), `hterm` (the
  terminal part keeps the position when the bind's operations begin the rest of `W`), both facts of the components.
* At S's objects (the recording pass `SBHBr.vOCS`'s parameters `jpS cfg sJ`, `nBS cfg sJ`, `(fun _ => 23)`, the block
  digests at `s`, the source part `jcSrcOCs`, the terminal part `jcTermOCHT` at `auLeaf lrV2OC.oc`, the tags and block
  configuration at `sJ`, the first rung `firstOCTA lrV2OC (cfg.pubAt s)`): **`gBlkS`**, **`gBlkS_trp`** (both
  component premises discharged: `SrcSkip.jcSrcOCs_log`, `PosBlkS.termS_trpW`).

Named premises: `hW` (the items of `W` begin the realized items) and `ho` (the block's output operations begin the rest
of `W`), both facts the twin's output gives by construction; none carries a conclusion. No probability bound; the
constant is untouched (`FixNXS.fixNX_le`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the fixture parameters `BlkRep.ncJP` the guarded block with the first
flag off asks nothing (`fx_off_log`); failure control: with the flag on it asks the two stage absorbs (`fx_on_log`), so
the guard is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.PosBlkS
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RepTwI
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.B6b.TowerExec ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.Replay (jcNewOC jcOpsN)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwPrim (prj)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwRung (auLeaf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TwTerm (jcTermOCHT)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosCh (TrpC trpC_ret trpC_mono trpC_bind AtW jOpsOC_trpC' reask_trpC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.PosBlkS (TrpW termS_trpW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SrcSkip (jcSrcOCs jcSrcOCs_log)
open ZK60.Lib.SegmentRun.JRunSoundClosure.TermPos (bindOps)

/-! ## 1. The guarded block and its agreement with `jcBlkOC` -/

section Blk

variable {L : ℕ} {SrcC FP : Type}

/-- **The guarded block**: `jcBlkOC` with the first guard (`p1`, the frame's operations within the cap) before
anything and the second (`p2 sc`, the tower's operations within the cap) after the frame's operations; on the second's
failure the output is the stage absorbs and the frame's operations (all asked). -/
def gBlk (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (p1 : Bool) (p2 : SrcC × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    OC (QB L) Dig ((List Op × Tr) × Bool) :=
  if p1 = true ∧ (jcPreOps J mS j fr).length ≤ nB j then
    (jcOpsN 2 t (jStageOps j (bdig0 j))).bind fun t0 =>
      (srcOC j fr t0).bind fun sc =>
        (jcOpsN (nB j) t0 (jcPreOps J mS j fr)).bind fun tM =>
          if p2 sc = true ∧ 6 + (sc.2.1.length + sc.2.2.length) ≤ nB j then
            (termOC j fr sc tM).bind fun term =>
              (jcOpsN (nB j) tM (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term)).bind fun t' =>
                .ret ((jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr
                  ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term), t'), true)
          else .ret ((jStageOps j (bdig0 j) ++ jcPreOps J mS j fr, tM), false)
  else .ret (([], t), false)

variable (H : QB L → Dig) (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
  (p1 : Bool) (p2 : SrcC × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr)

/-- The source part's value at the oracle (after the stage absorbs). -/
def scAt : SrcC × List Fp2 × List Fp2 :=
  (srcOC j fr ((jcOpsN (L := L) 2 t (jStageOps j (bdig0 j))).run H)).run H

theorem gBlk_unfold (h1 : p1 = true ∧ (jcPreOps J mS j fr).length ≤ nB j) :
    gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t =
      (jcOpsN 2 t (jStageOps j (bdig0 j))).bind fun t0 =>
        (srcOC j fr t0).bind fun sc =>
          (jcOpsN (nB j) t0 (jcPreOps J mS j fr)).bind fun tM =>
            if p2 sc = true ∧ 6 + (sc.2.1.length + sc.2.2.length) ≤ nB j then
              (termOC j fr sc tM).bind fun term =>
                (jcOpsN (nB j) tM (jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term)).bind fun t' =>
                  .ret ((jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr
                    ++ jTowerOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 term), t'), true)
            else .ret ((jStageOps j (bdig0 j) ++ jcPreOps J mS j fr, tM), false) := by
  unfold gBlk
  rw [if_pos h1]

/-- **Both guards passing at the realized source value: `jcBlkOC`'s log.** -/
theorem gBlk_log_ok (h1 : p1 = true ∧ (jcPreOps J mS j fr).length ≤ nB j)
    (h2 : p2 (scAt H bdig0 srcOC j fr t) = true
      ∧ 6 + ((scAt H bdig0 srcOC j fr t).2.1.length + (scAt H bdig0 srcOC j fr t).2.2.length) ≤ nB j) :
    ((gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).runLog H).2
      = ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).runLog H).2 := by
  rw [gBlk_unfold J mS bdig0 nB srcOC termOC p1 p2 j fr t h1]
  unfold jcBlkOC
  rw [OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
  rw [show (srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run H)).run H = scAt H bdig0 srcOC j fr t from rfl,
    if_pos h2, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind, OC.runLog_bind]
  rfl

/-- **Both guards passing at the realized source value: `jcBlkOC`'s value and `true`.** -/
theorem gBlk_run_ok (h1 : p1 = true ∧ (jcPreOps J mS j fr).length ≤ nB j)
    (h2 : p2 (scAt H bdig0 srcOC j fr t) = true
      ∧ 6 + ((scAt H bdig0 srcOC j fr t).2.1.length + (scAt H bdig0 srcOC j fr t).2.2.length) ≤ nB j) :
    (gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).run H
      = ((jcBlkOC J mS bdig0 nB srcOC termOC j fr t).run H, true) := by
  rw [gBlk_unfold J mS bdig0 nB srcOC termOC p1 p2 j fr t h1]
  unfold jcBlkOC
  rw [OC.run_bind, OC.run_bind, OC.run_bind, OC.run_bind, OC.run_bind, OC.run_bind]
  rw [show (srcOC j fr ((jcOpsN 2 t (jStageOps j (bdig0 j))).run H)).run H = scAt H bdig0 srcOC j fr t from rfl,
    if_pos h2, OC.run_bind, OC.run_bind, OC.run_bind, OC.run_bind]
  rfl

end Blk

/-! ## 2. Helpers -/

section Help

variable {It Q D : Type} (C : ZK60.Sound.ChainEnc It Q D) (H : Q → D) (its : List It)

/-- **A triple's post-condition may name the computation's value at the oracle.** -/
theorem trpC_pin {α : Type} {n : ℕ} {Qp : List (Q × D) → α → Prop} {P : List (Q × D)} {c : OC Q D α}
    (h : TrpC C H its n Qp P c) : TrpC C H its n (fun P' v => Qp P' v ∧ v = c.run H) P c :=
  ⟨h.1, h.2, rfl⟩

/-- A twin triple gives the projection's triple. -/
theorem trpC_prj {α : Type} {n : ℕ} {Qp : List (Q × D) → α → Prop} {P : List (Q × D)}
    {x : OC Q D (α × List Op)} (h : TrpC C H its n (fun P' v => Qp P' v.1) P x) : TrpC C H its n Qp P (prj x) := by
  unfold prj
  exact trpC_mono C H its (le_of_eq (Nat.add_zero n)) (fun _ _ h => h)
    (trpC_bind C H its x _ h fun _ p hp => trpC_ret C H its p.1 hp)

theorem pfx_left {a b c : List Op} (h : a ++ b <+: c) : a <+: c :=
  (List.prefix_append a b).trans h

theorem pfx_drop {a b W : List Op} {m : ℕ} (h : a ++ b <+: W.drop m) : b <+: W.drop (m + a.length) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, ?_⟩
  rw [← List.drop_drop, ← hr, List.append_assoc, List.drop_left]

theorem tower_split (aRoot hRoot : Dig) (va vh : List Fp2) (term : Tr) :
    jTowerOps aRoot hRoot va vh term = bindOps aRoot hRoot va vh ++ List.replicate (va.length + vh.length) .squeeze
      ++ [.absorb (ascii "b6b-checked-tower-terminal") term.state.toList,
        .absorb (ascii "b6b-checked-tower-draws") (le64 term.counter)] := rfl

end Help

/-! ## 3. The account of a guarded block -/

section Trp

variable {L : ℕ} (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (H : QB L → Dig) (its : List (ItB L)) (W : List Op)
  (hW : Exec.opItems 0 W <+: its.map Subtype.val)
include hW

/-- `jcOpsN n` of operations within the cap that begin the rest of `W`. -/
theorem opsN_trpC (P : List (QB L × Dig)) (t : Tr) (m n : ℕ) (hA : AtW key domain H W P t m) (ops : List Op)
    (hn : ops.length ≤ n) (hops : ops <+: W.drop m) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' t' => AtW key domain H W P' t' (m + ops.length)) P
      (jcOpsN n t ops) := by
  unfold jcOpsN
  rw [List.take_of_length_le hn]
  exact jOpsOC_trpC' key domain hs hL H its W hW P t m hA ops hops

/-- **THE GUARDED BLOCK HAS NO COUNTED POSITION**: from a transcript at chain position `m` of `W`, when the block's
output operations begin the rest of `W`, every entry of its log is accounted (`PosC 0`) and the transcript after it is at
position `m + |output|`. -/
theorem gBlk_trp {SrcC FP : Type} (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
    (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
    (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
    (p1 : Bool) (p2 : SrcC × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8))
    (hsrc : ∀ (P : List (QB L × Dig)) (t0 : Tr) (m : ℕ), AtW key domain H W P t0 m →
      jcPreOps J mS j fr <+: W.drop m →
      TrpC (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' t0 m) P (srcOC j fr t0))
    (hterm : ∀ (sc : SrcC × List Fp2 × List Fp2) (P : List (QB L × Dig)) (tM : Tr) (m : ℕ),
      AtW key domain H W P tM m →
      bindOps fr.1.aRoot fr.1.hRoot sc.2.1 sc.2.2 ++ List.replicate (sc.2.1.length + sc.2.2.length) .squeeze
        <+: W.drop m →
      TrpC (chainEncB key domain hs L hL) H its 0 (fun P' _ => AtW key domain H W P' tM m) P (termOC j fr sc tM))
    (P : List (QB L × Dig)) (t : Tr) (m : ℕ) (hA : AtW key domain H W P t m)
    (ho : ((gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t).run H).1.1 <+: W.drop m) :
    TrpC (chainEncB key domain hs L hL) H its 0 (fun P' v => AtW key domain H W P' v.1.2 (m + v.1.1.length)) P
      (gBlk J mS bdig0 nB srcOC termOC p1 p2 j fr t) := by
  by_cases h1 : p1 = true ∧ (jcPreOps J mS j fr).length ≤ nB j
  · rw [gBlk_unfold J mS bdig0 nB srcOC termOC p1 p2 j fr t h1] at ho ⊢
    rw [OC.run_bind, OC.run_bind, OC.run_bind] at ho
    -- the prefix facts at the realized values
    have hSP : jStageOps j (bdig0 j) ++ jcPreOps J mS j fr <+: W.drop m := by
      split_ifs at ho with h2
      · rw [OC.run_bind, OC.run_bind] at ho
        exact (show jStageOps j (bdig0 j) ++ jcPreOps J mS j fr
          <+: jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ _) by
            rw [← List.append_assoc]; exact List.prefix_append _ _).trans ho
      · exact ho
    have hS : jStageOps j (bdig0 j) <+: W.drop m := pfx_left hSP
    have hPre : jcPreOps J mS j fr <+: W.drop (m + (jStageOps j (bdig0 j)).length) := pfx_drop hSP
    refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
      (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (trpC_pin _ H its
        (opsN_trpC key domain hs hL H its W hW P t m 2 hA _ (le_of_eq rfl) hS)) fun P1 t0 ht0 => ?_)
    obtain ⟨hA1, rfl⟩ := ht0
    refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
      (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (trpC_pin _ H its (hsrc P1 _ _ hA1 hPre)) fun P2 sc hsc => ?_)
    obtain ⟨hA2, rfl⟩ := hsc
    refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
      (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (trpC_pin _ H its
        (opsN_trpC key domain hs hL H its W hW P2 _ _ (nB j) hA2 _ h1.2 hPre)) fun P3 tM htM => ?_)
    obtain ⟨hA3, rfl⟩ := htM
    split_ifs at ho ⊢ with h2
    · rw [OC.run_bind, OC.run_bind] at ho
      have hT := pfx_drop (pfx_drop (show jStageOps j (bdig0 j) ++ (jcPreOps J mS j fr ++ _) <+: W.drop m from ho))
      have hbo := pfx_left (show bindOps _ _ _ _ ++ _ ++ _ <+: _ from (tower_split _ _ _ _ _) ▸ hT)
      refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
        (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (trpC_pin _ H its (hterm _ P3 _ _ hA3 hbo)) fun P4 term hterm' => ?_)
      obtain ⟨hA4, rfl⟩ := hterm'
      refine trpC_mono _ H its (le_of_eq (Nat.add_zero 0)) (fun _ _ h => h)
        (trpC_bind _ H its (n1 := 0) (n2 := 0) _ _ (opsN_trpC key domain hs hL H its W hW P4 _ _ (nB j) hA4 _
          (by rw [jTowerOps_length]; omega) hT) fun P5 t' hA5 => trpC_ret _ H its _ ?_)
      simp only [List.length_append]
      rw [← Nat.add_assoc, ← Nat.add_assoc]
      exact hA5
    · refine trpC_ret _ H its _ ?_
      simp only [List.length_append]
      rw [← Nat.add_assoc]
      exact hA3
  · unfold gBlk
    rw [if_neg h1]
    refine trpC_ret _ H its _ ?_
    show AtW key domain H W P t (m + 0)
    rw [Nat.add_zero]
    exact hA

end Trp

/-! ## 4. At S -/

section AtS

open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.ProtocolClassify (ClsStmt)
open ZK60.J.Blk (jCfgV2)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.QLTree (lrV2OC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBAuS (firstOCTA)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHBr (nBS)

variable {Hdr PB Θ : Type} {R : ClassifyRunPublicP shieldS0} (Lq : ℕ) (cfg : JDeployedConfigS Hdr PB Θ R)

/-- S's terminal part (the projection of the recording one). -/
noncomputable def termS (sJ s : ClsStmt Hdr) :
    ℕ → Core × Option (List UInt8) → BlockSrc × List Fp2 × List Fp2 → Tr → OC (QB Lq) Dig Tr :=
  fun j fr sc t => prj (jcTermOCHT (auLeaf (lrV2OC (L := Lq)).oc) (cfg.pubAt sJ).tags
    (jCfgV2 (cfg.pubAt sJ).blockKey (cfg.pubAt sJ).nttLog) (firstOCTA lrV2OC (cfg.pubAt s)) (nBS cfg sJ) j fr sc t)

/-- **S's guarded block**: `gBlk` at the recording pass's parameters at `(sJ, s)`. -/
noncomputable def gBlkS (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (p1 : Bool)
    (p2 : BlockSrc × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8)) (t : Tr) :
    OC (QB Lq) Dig ((List Op × Tr) × Bool) :=
  gBlk (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ) (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0)
    (termS Lq cfg sJ s) p1 p2 j fr t

/-- **S'S GUARDED BLOCK HAS NO COUNTED POSITION** (`gBlk_trp` with the source part's re-ask, `jcSrcOCs_log`, and S's
terminal part, `termS_trpW`). -/
theorem gBlkS_trp (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (H : QB Lq → Dig) (its : List (ItB Lq)) (W : List Op) (hW : Exec.opItems 0 W <+: its.map Subtype.val)
    (sJ s : ClsStmt Hdr) (d0 : BlockSrc × List Fp2 × List Fp2) (p1 : Bool)
    (p2 : BlockSrc × List Fp2 × List Fp2 → Bool) (j : ℕ) (fr : Core × Option (List UInt8))
    (P : List (QB Lq × Dig)) (t : Tr) (m : ℕ) (hA : AtW cfg.key cfg.domain H W P t m)
    (ho : ((gBlkS Lq cfg sJ s d0 p1 p2 j fr t).run H).1.1 <+: W.drop m) :
    TrpC (chainEncB cfg.key cfg.domain hs Lq hL) H its 0
      (fun P' v => AtW cfg.key cfg.domain H W P' v.1.2 (m + v.1.1.length)) P (gBlkS Lq cfg sJ s d0 p1 p2 j fr t) :=
  gBlk_trp cfg.key cfg.domain hs hL H its W hW (jpS cfg sJ) (fun _ => 23) (cfg.pubAt s).blockDigest (nBS cfg sJ)
    (jcSrcOCs (jpS cfg sJ) (nBS cfg sJ) d0) (termS Lq cfg sJ s) p1 p2 j fr
    (fun P0 t0 m0 hA0 hpre => reask_trpC cfg.key cfg.domain hs hL H its W hW P0 t0 m0 hA0 _ hpre _
      (jcSrcOCs_log H (jpS cfg sJ) (fun _ => 23) (nBS cfg sJ) d0 j fr t0))
    (fun sc P0 tM m0 hA0 hbo => trpC_prj _ H its
      (termS_trpW Lq cfg hs hL H its W hW sJ s (nBS cfg sJ) j fr sc P0 tM m0 hA0 hbo))
    P t m hA ho

end AtS

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- The fixture's guarded block (`L = 256`, `BlkRep.ncBlkOC`'s parameters), at the first flag `p1`. -/
def gfxBlk (p1 : Bool) (fr : Core × Option (List UInt8)) (t : Tr) : OC (QB 256) Dig ((List Op × Tr) × Bool) :=
  gBlk (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 1000) (fun _ _ _ => .ret ((), [], []))
    (fun _ _ _ t => .ret t) p1 (fun _ => false) 0 fr t

/-- The fixture's oracle. -/
def gfxH : QB 256 → Dig := fun _ => zeroDig

/-- **With the first flag off the guarded block asks nothing.** -/
theorem fx_off_log (fr : Core × Option (List UInt8)) (t : Tr) : ((gfxBlk false fr t).runLog gfxH).2 = [] := by
  unfold gfxBlk gBlk
  rw [if_neg (by simp)]
  rfl

/-- **Failure control: with the flag on (and the frame within the cap) it asks at least the two stage absorbs.** -/
theorem fx_on_log (fr : Core × Option (List UInt8)) (t : Tr)
    (hc : (jcPreOps (fun _ => ncJP) (fun _ => 0) 0 fr).length ≤ 1000) :
    2 ≤ ((gfxBlk true fr t).runLog gfxH).2.length := by
  unfold gfxBlk
  rw [gBlk_unfold _ _ _ _ _ _ _ _ _ _ _ ⟨rfl, hc⟩, OC.runLog_bind, List.length_append,
    show jcOpsN (L := 256) 2 t (jStageOps 0 zeroDig) = jOpsOC t (jStageOps 0 zeroDig) from rfl,
    ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI.jOpsOC_log_length gfxH t _ (by
      intro op hop
      simp only [jStageOps, List.mem_cons, List.mem_nil_iff, or_false] at hop
      rcases hop with rfl | rfl <;> decide)]
  simp [jStageOps]

/-- The fixture frame (`Replay.ncCore`, no source bytes) is within the cap. -/
theorem fx_pre : (jcPreOps (fun _ => ncJP) (fun _ => 0) 0
    (ZK60.Lib.SegmentRun.JRunSoundClosure.Replay.ncCore, none)).length ≤ 1000 := by
  decide

/-- The component's non-vacuity (gate convention): with the first flag off the guarded block asks nothing; with it on it
asks the stage absorbs (failure control: the guard decides whether anything is asked). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Core × Option (List UInt8)
  premises fr := (jcPreOps (fun _ => ncJP) (fun _ => 0) 0 fr).length ≤ 1000
  honestAccepts fr := ((gfxBlk false fr ⟨zeroDig, 0, none⟩).runLog gfxH).2 = []
    ∧ 2 ≤ ((gfxBlk true fr ⟨zeroDig, 0, none⟩).runLog gfxH).2.length

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(ZK60.Lib.SegmentRun.JRunSoundClosure.Replay.ncCore, none), fx_pre, fx_off_log _ _, fx_on_log _ _ fx_pre⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS

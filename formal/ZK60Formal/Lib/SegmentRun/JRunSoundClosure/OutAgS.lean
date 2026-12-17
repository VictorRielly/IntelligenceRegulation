/-
Profile J v2 (D109), D105's own-query route (3), step (b') for OUT-C, condition 1 of the coordinator's ruling on
FINDING 28 (the twin agrees with the stage prover on accepting runs): **the loop agreement lemma**.

When every block on the stage prover's loop is within its caps (`CapAt`: the frame's operations within `nB j`, the
tower's `6 + |va| + |vh|` within `nB j` at the realized source value) and the loop's final operations are paddable to
`(hl, hq)` (`Pad`), the guarded loop with the paddability flags (`gbF`) has the stage prover's loop's log and value
(alive): every flag passes because each block's operations are a prefix of the final ones (`OutTwS.pad_pfx`) and the
tower's are paddable at any terminal transcript (`OutTwS.tower_shape`).

* `jcLoopOC_step_mono`: one step of the stage prover's loop only appends operations;
* `gbF` (the guarded block with the flags `OutTwS.fl1`, `fl2`), `CapAt`;
* **`gLoop_agree`** (`n` steps: the same log, and the value alive).

Named premises: `hcap` (the caps along the stage prover's loop) and `hW0` (its final operations paddable): facts of the
accepted run at S (the caps from acceptance, the counts from the run's schedule), to be discharged at S's traces. None
carries a conclusion. No probability bound; the constant is untouched.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `GLoopS`'s fixture (a position tag of two queries, a frame decoder that
decodes nothing) and `GBlkS`'s block parameters, `gLoop_agree` gives one step's agreement of logs (`fx_agree1`; the
caps hold vacuously, the empty operations are paddable to `(0, 0)`); failure control: a guarded loop that is not alive
stays not alive (`fx_dead`), so the alive flag the lemma returns is load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.OutTwS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Link ZK60.Exec.Block ZK60.ProtocolClassify ZK60.B6b.TowerExec
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC (jcLoopOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (jcBlkOC jcPreOps)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GBlkS (gBlk scAt gBlk_log_ok gBlk_run_ok)
open ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS (gStep gLoop)
open ZK60.Lib.SegmentRun.JRunSoundClosure.OutTwS (Pad pad_pfx tower_shape fl1 fl2)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RepTwI (twRun_ret twRunLog_ret)

section Agree

variable {L : ℕ} (hl hq : ℕ) (H : QB L → Dig) {SrcC FP Bytes : Type}
  (J : ℕ → JParams SrcC FP) (mS : ℕ → ℕ) (bdig0 : ℕ → Dig) (nB : ℕ → ℕ)
  (srcOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (SrcC × List Fp2 × List Fp2))
  (termOC : ℕ → Core × Option (List UInt8) → SrcC × List Fp2 × List Fp2 → Tr → OC (QB L) Dig Tr)
  (decFC : ℕ → Bytes → Dig → Dig → OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)))
  (posC : Tr → OC (QB L) Dig Dig) (b : Dig) (segs : List Bytes)

/-- The guarded block with the paddability flags. -/
noncomputable def gbF : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB L) Dig ((List Op × Tr) × Bool) :=
  fun j fr t asked => gBlk J mS bdig0 nB srcOC termOC (fl1 hl hq L J mS bdig0 asked j fr)
    (fl2 hl hq L J mS bdig0 asked j fr) j fr t

/-- **The caps at step `j` from the state `y`**: when block `j`'s frame decodes, its operations and the tower's are
within `nB j`. -/
def CapAt (j : ℕ) (y : Tr × List Op) : Prop :=
  ∀ (raw : Bytes) (d : (Core × Option (List UInt8)) × Dig), segs[j + 1]? = some raw →
    (decFC j raw b ((posC y.1).run H)).run H = some d →
      (jcPreOps J mS j d.1).length ≤ nB j ∧
      6 + ((scAt H bdig0 srcOC j d.1 y.1).2.1.length + (scAt H bdig0 srcOC j d.1 y.1).2.2.length) ≤ nB j

theorem jcLoopOC_step_mono (blkOC : ℕ → Core × Option (List UInt8) → Tr → OC (QB L) Dig (List Op × Tr))
    (x : Tr × List Op) (n : ℕ) :
    ((jcLoopOC decFC posC b blkOC segs x n).run H).2 <+: ((jcLoopOC decFC posC b blkOC segs x (n + 1)).run H).2 := by
  rw [ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC.jcLoopOC.eq_2, OC.run_bind]
  generalize (jcLoopOC decFC posC b blkOC segs x n).run H = y
  rcases segs[n + 1]? with _ | raw
  · exact List.prefix_refl _
  · dsimp only
    rw [OC.run_bind, OC.run_bind]
    rcases (decFC n raw b ((posC y.1).run H)).run H with _ | d
    · exact List.prefix_refl _
    · dsimp only
      rw [OC.run_bind]
      exact List.prefix_append _ _

/-- **THE LOOP AGREEMENT LEMMA**: within the caps along the stage prover's loop and with its final operations paddable,
the guarded loop with the flags has the stage prover's loop's log, and its value alive. -/
theorem gLoop_agree (W0 : List Op) (hW0 : Pad hl hq L W0) :
    ∀ (n : ℕ) (x : Tr × List Op),
      (∀ j, j < n → CapAt H J mS bdig0 nB srcOC decFC posC b segs j
        ((jcLoopOC decFC posC b (jcBlkOC J mS bdig0 nB srcOC termOC) segs x j).run H)) →
      ((jcLoopOC decFC posC b (jcBlkOC J mS bdig0 nB srcOC termOC) segs x n).run H).2 <+: W0 →
      ((gLoop decFC posC b (gbF hl hq J mS bdig0 nB srcOC termOC) segs (x, true) n).runLog H).2
          = ((jcLoopOC decFC posC b (jcBlkOC J mS bdig0 nB srcOC termOC) segs x n).runLog H).2
        ∧ (gLoop decFC posC b (gbF hl hq J mS bdig0 nB srcOC termOC) segs (x, true) n).run H
          = ((jcLoopOC decFC posC b (jcBlkOC J mS bdig0 nB srcOC termOC) segs x n).run H, true)
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, x, hc, hp => by
    obtain ⟨ihl, ihr⟩ := gLoop_agree W0 hW0 n x (fun j hj => hc j (by omega))
      ((jcLoopOC_step_mono H decFC posC b segs _ x n).trans hp)
    have hcn := hc n (by omega)
    rw [ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC.jcLoopOC.eq_2] at hp
    rw [ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS.gLoop.eq_2,
      ZK60.Lib.SegmentRun.JRunSoundClosure.RepOC.jcLoopOC.eq_2]
    rw [OC.runLog_bind, OC.runLog_bind, OC.run_bind, OC.run_bind, ihl, ihr]
    rw [OC.run_bind] at hp
    generalize (jcLoopOC decFC posC b (jcBlkOC J mS bdig0 nB srcOC termOC) segs x n).run H = y at hcn hp ⊢
    unfold gStep
    rw [if_pos (show (y, true).2 = true from rfl)]
    rcases hseg : segs[n + 1]? with _ | raw
    · exact ⟨rfl, rfl⟩
    rw [hseg] at hp
    dsimp only at hp ⊢
    rw [OC.run_bind, OC.run_bind] at hp
    rcases hd : (decFC n raw b ((posC y.1).run H)).run H with _ | d
    · refine ⟨?_, ?_⟩
      · simp only [OC.runLog_bind, OC.run_bind, hd, twRunLog_ret, twRun_ret]
      · simp only [OC.run_bind, hd, twRun_ret]
    rw [hd] at hp
    dsimp only at hp
    rw [OC.run_bind] at hp
    obtain ⟨h1c, h2c⟩ := hcn raw d hseg hd
    obtain ⟨term, hops⟩ : ∃ term, ((jcBlkOC J mS bdig0 nB srcOC termOC n d.1 y.1).run H).1
        = jStageOps n (bdig0 n) ++ (jcPreOps J mS n d.1 ++ jTowerOps d.1.1.aRoot d.1.1.hRoot
          (scAt H bdig0 srcOC n d.1 y.1).2.1 (scAt H bdig0 srcOC n d.1 y.1).2.2 term) := by
      simp only [jcBlkOC, OC.run_bind, OC.run]
      exact ⟨_, rfl⟩
    have hP : Pad hl hq L (y.2 ++ (jStageOps n (bdig0 n) ++ (jcPreOps J mS n d.1 ++ jTowerOps d.1.1.aRoot d.1.1.hRoot
        (scAt H bdig0 srcOC n d.1 y.1).2.1 (scAt H bdig0 srcOC n d.1 y.1).2.2 term))) := by
      rw [← hops]
      exact pad_pfx hp hW0
    have hf1 : fl1 hl hq L J mS bdig0 y.2 n d.1 = true := by
      refine @decide_eq_true _ (Classical.propDecidable _) (pad_pfx ⟨jTowerOps d.1.1.aRoot d.1.1.hRoot
        (scAt H bdig0 srcOC n d.1 y.1).2.1 (scAt H bdig0 srcOC n d.1 y.1).2.2 term, ?_⟩ hP)
      simp only [List.append_assoc]
    have hf2 : fl2 hl hq L J mS bdig0 y.2 n d.1 (scAt H bdig0 srcOC n d.1 y.1) = true := by
      refine @decide_eq_true _ (Classical.propDecidable _) ?_
      have h := hP
      rw [← List.append_assoc, ← List.append_assoc] at h ⊢
      exact tower_shape _ _ _ _ _ _ _ h
    have hlog := gBlk_log_ok H J mS bdig0 nB srcOC termOC (fl1 hl hq L J mS bdig0 y.2 n d.1)
      (fl2 hl hq L J mS bdig0 y.2 n d.1) n d.1 y.1 ⟨hf1, h1c⟩ ⟨hf2, h2c⟩
    have hrun := gBlk_run_ok H J mS bdig0 nB srcOC termOC (fl1 hl hq L J mS bdig0 y.2 n d.1)
      (fl2 hl hq L J mS bdig0 y.2 n d.1) n d.1 y.1 ⟨hf1, h1c⟩ ⟨hf2, h2c⟩
    refine ⟨?_, ?_⟩
    · simp only [OC.runLog_bind, OC.run_bind, hd, gbF, twRunLog_ret, twRun_ret]
      rw [hlog]
    · simp only [OC.run_bind, hd, gbF, twRun_ret]
      rw [hrun]

end Agree

/-! ## Non-vacuity -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.GLoopS (lfxDec lfxPos)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BlkRep (ncJP)

/-- The fixture's guarded block (`GBlkS`'s parameters) with the flags. -/
noncomputable def fxGb : ℕ → Core × Option (List UInt8) → Tr → List Op → OC (QB 256) Dig ((List Op × Tr) × Bool) :=
  gbF 0 0 (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 1000) (fun _ _ _ => .ret ((), [], []))
    (fun _ _ _ t => .ret t)

theorem fx_pad0 : Pad 0 0 256 ([] : List Op) := ⟨by simp [sqN], by simp [sqN], by simp⟩

/-- **One step's agreement of logs** (`gLoop_agree` at the fixture). -/
theorem fx_agree1 (H : QB 256 → Dig) :
    ((gLoop lfxDec lfxPos zeroDig fxGb [(), ()] ((⟨zeroDig, 0, none⟩, []), true) 1).runLog H).2
      = ((jcLoopOC lfxDec lfxPos zeroDig (jcBlkOC (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 1000)
          (fun _ _ _ => .ret ((), [], [])) (fun _ _ _ t => .ret t)) [(), ()] (⟨zeroDig, 0, none⟩, []) 1).runLog H).2 :=
  (gLoop_agree 0 0 H (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 1000) (fun _ _ _ => .ret ((), [], []))
    (fun _ _ _ t => .ret t) lfxDec lfxPos zeroDig [(), ()] [] fx_pad0 1 (⟨zeroDig, 0, none⟩, [])
    (fun _ _ _ _ _ hd => absurd hd (fun h => by cases h)) (List.prefix_refl _)).1

/-- **Failure control**: a guarded loop that is not alive stays not alive. -/
theorem fx_dead (H : QB 256 → Dig) :
    ((gLoop lfxDec lfxPos zeroDig fxGb [(), ()] ((⟨zeroDig, 0, none⟩, []), false) 1).run H).2 = false := rfl

/-- The component's non-vacuity (gate convention): with the empty operations paddable, one step of the guarded loop has
the stage prover's loop's log (`gLoop_agree`); a loop that is not alive stays not alive (failure control). -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := QB 256 → Dig
  premises _ := Pad 0 0 256 ([] : List Op)
  honestAccepts H := ((gLoop lfxDec lfxPos zeroDig fxGb [(), ()] ((⟨zeroDig, 0, none⟩, []), true) 1).runLog H).2
      = ((jcLoopOC lfxDec lfxPos zeroDig (jcBlkOC (fun _ => ncJP) (fun _ => 0) (fun _ => zeroDig) (fun _ => 1000)
          (fun _ _ _ => .ret ((), [], [])) (fun _ _ _ t => .ret t)) [(), ()] (⟨zeroDig, 0, none⟩, []) 1).runLog H).2
    ∧ ((gLoop lfxDec lfxPos zeroDig fxGb [(), ()] ((⟨zeroDig, 0, none⟩, []), false) 1).run H).2 = false

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fun _ => zeroDig, fx_pad0, fx_agree1 _, fx_dead _⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.OutAgS

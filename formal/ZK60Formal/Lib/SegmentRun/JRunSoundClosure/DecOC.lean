/-
D102 step 7, lane J7 closure, session 18, option (A) piece 2 (Neon 2026-12-05T06:45:00Z, the record-field finding
06:42:26Z): **the installed BLOCK-FRAME decoder as an oracle computation.**

The installed `RunSteps.decodeFrame` (`RunPub.runStepsPub_decodeFrame`) guards `layoutOk k`, then decodes block `k`'s
frame with `BlockWire.decodeInstalledJBlock H` (`jDecode` at block `k`'s geometry with the frontier expansion
`RetainedFrontier.expand H tag (maskColumns g_k)`). The expansion READS THE ORACLE. This file gives the decoder as an
oracle computation that asks exactly the expansion's queries:

* `RdO L α`: a byte reader that may ask the oracle; `RdO.lift` (a pure reader), `RdO.bnd` (a pure reader, then an
  oracle reader), `RdO.bndO` (an oracle reader, then another), with the run equations `RdO.run_lift`, `RdO.run_bnd`,
  `RdO.run_bndO` (pointwise, to J6's `Rd.bnd`) and budgets `RdO.bnd_bounded`, `RdO.bndO_bounded`;
* `rdRestoreOC` (`Opening::decode`: its ONE expansion call is the oracle computation `expOC`), `rdMaskTowerOC`,
  `rdJBodyOC`, `jDecodeOC`, each with a run equation to J6's reader at the expansion `fun … => (expOC …).run G`;
* `decodeInstalledJBlockOC` (expansion `RetainedFrontierOC.expandOC tag (maskColumns g)`) with
  `decodeInstalledJBlockOC_run` (`= BlockWire.decodeInstalledJBlock (liftH G) …`);
* **`decFrameOC V k bytes binding start`** with **`decFrameOC_run`**: `(decFrameOC V k bytes b s).run G =
  (runStepsPub (liftH G) V).decodeFrame k bytes b s` (the installed field exactly), and **`decFrameOC_bounded`**:
  at most `(2 + g.maskPath) · g.maskChecks` queries at block `k`'s geometry `g` (`expandOC_bounded`).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `L = 64`, the restore reader on the four-byte length `1` and the
one-byte compact record `[0]` asks its expansion's query (`rdRestoreOC_asks`: an expansion with one query makes the
reader NOT bounded by `0`), while a reader refused before its expansion asks nothing (`rdRestoreOC_refused0`).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontierOC
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.RunPub
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.J
open ZK60.J.Blk (JFrame jCoreOf jDecode jLimit jValidates rdRestore rdMaskTower rdJBody rdJHeader rdU32)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontierOC (expandOC expandOC_run expandOC_bounded)
open ZK60.Lib.SegmentRun.JHonest.BlockWire (blockTowerCap maskColumns retainedMaskExtent decodeInstalledJBlock)
open ZK60.Lib.SegmentRun.JHonest.WireVerify (PublicInstance)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub runStepsPub_decodeFrame)

/-! ## 1. Readers that may ask the oracle -/

section RdO

variable {L : ℕ} {α β : Type}

/-- A byte reader that may ask the oracle. -/
abbrev RdO (L : ℕ) (α : Type) : Type := List UInt8 → OC (QB L) Dig (Except String (α × List UInt8))

/-- A pure reader, asking nothing. -/
def RdO.lift (r : Rd α) : RdO L α := fun bs => .ret (r bs)

/-- A pure reader, then an oracle reader on what is left. -/
def RdO.bnd (r : Rd α) (f : α → RdO L β) : RdO L β := fun bs =>
  match r bs with
  | .ok (a, rest) => f a rest
  | .error e => .ret (.error e)

/-- An oracle reader, then another on what is left. -/
def RdO.bndO (x : RdO L α) (f : α → RdO L β) : RdO L β := fun bs =>
  (x bs).bind fun r =>
    match r with
    | .ok (a, rest) => f a rest
    | .error e => .ret (.error e)

theorem RdO.run_lift (G : QB L → Dig) (r : Rd α) (bs : List UInt8) : (RdO.lift (L := L) r bs).run G = r bs := rfl

theorem RdO.run_bnd (G : QB L → Dig) (r : Rd α) (f : α → RdO L β) (bs : List UInt8) :
    (RdO.bnd r f bs).run G = Rd.bnd r (fun a rest => (f a rest).run G) bs := by
  unfold RdO.bnd Rd.bnd
  rcases r bs with e | ⟨a, rest⟩
  · rfl
  · rfl

theorem RdO.run_bndO (G : QB L → Dig) (x : RdO L α) (f : α → RdO L β) (bs : List UInt8) :
    (RdO.bndO x f bs).run G = Rd.bnd (fun bs' => (x bs').run G) (fun a rest => (f a rest).run G) bs := by
  unfold RdO.bndO Rd.bnd
  rw [OC.run_bind]
  dsimp only
  rcases (x bs).run G with e | ⟨a, rest⟩
  · rfl
  · rfl

/-- A computation followed by a pure answer asks what the computation asks. -/
theorem bind_ret_bounded {α β : Type} {x : OC (QB L) Dig α} {n : ℕ} (hx : x.Bounded n) (f : α → β) :
    (x.bind fun a => OC.ret (f a)).Bounded n := by
  have := OC.Bounded.bind (k := fun a => OC.ret (f a)) (q := 0) hx (fun _ => trivial)
  simpa using this

theorem RdO.lift_bounded (r : Rd α) (n : ℕ) (bs : List UInt8) : (RdO.lift (L := L) r bs).Bounded n := trivial

theorem RdO.bnd_bounded (r : Rd α) (f : α → RdO L β) (n : ℕ) (hf : ∀ a rest, (f a rest).Bounded n)
    (bs : List UInt8) : (RdO.bnd r f bs).Bounded n := by
  unfold RdO.bnd
  rcases r bs with e | ⟨a, rest⟩
  · trivial
  · exact hf a rest

theorem RdO.bndO_bounded (x : RdO L α) (f : α → RdO L β) (n₁ n₂ : ℕ) (hx : ∀ bs, (x bs).Bounded n₁)
    (hf : ∀ a rest, (f a rest).Bounded n₂) (bs : List UInt8) : (RdO.bndO x f bs).Bounded (n₁ + n₂) := by
  unfold RdO.bndO
  refine OC.Bounded.bind (hx bs) fun r => ?_
  rcases r with e | ⟨a, rest⟩
  · trivial
  · exact hf a rest

theorem RdO.bndO_lift_bounded (x : RdO L α) (r : α → Rd β) (n : ℕ) (hx : ∀ bs, (x bs).Bounded n)
    (bs : List UInt8) : (RdO.bndO x (fun a => RdO.lift (r a)) bs).Bounded n := by
  have := RdO.bndO_bounded x (fun a => RdO.lift (r a)) n 0 hx (fun a rest => RdO.lift_bounded (r a) 0 rest) bs
  simpa using this

end RdO

/-! ## 2. J6's frame reader with its one expansion asked -/

section Frame

variable {L : ℕ}

/-- **`Opening::decode`** (`rdRestore`) with its expansion an oracle computation: the clear bytes, the compact length
(refused above the limit), the compact bytes, then `expOC` on them. -/
def rdRestoreOC (clear : ℕ) (limit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) : RdO L (List UInt8) := fun bs =>
  match limit with
  | .error e => .ret (.error e)
  | .ok lim =>
    RdO.bnd (rdBytes clear) (fun c => RdO.bnd rdU32 fun n =>
      RdO.bnd (Rd.guard (lim < n) "compact opening exceeds geometry") fun _ =>
      RdO.bnd (rdBytes n) fun w => fun rest =>
        (expOC w).bind fun r => .ret (
          match r with
          | .ok recs => .ok (c ++ recs, rest)
          | .error e => .error e)) bs

theorem rdRestoreOC_run (G : QB L → Dig) (clear : ℕ) (limit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (bs : List UInt8) :
    (rdRestoreOC clear limit expOC bs).run G = rdRestore clear limit (fun w => (expOC w).run G) bs := by
  unfold rdRestoreOC rdRestore
  rcases limit with e | lim
  · rfl
  · simp only [RdO.run_bnd, OC.run_bind]
    rfl

theorem rdRestoreOC_bounded (clear : ℕ) (limit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (n : ℕ)
    (hE : ∀ w, (expOC w).Bounded n) (bs : List UInt8) : (rdRestoreOC clear limit expOC bs).Bounded n := by
  unfold rdRestoreOC
  rcases limit with e | lim
  · trivial
  · refine RdO.bnd_bounded _ _ n (fun c _ => RdO.bnd_bounded _ _ n (fun m _ => RdO.bnd_bounded _ _ n
      (fun _ _ => RdO.bnd_bounded _ _ n (fun w rest => ?_) _) _) _) bs
    exact bind_ret_bounded (hE w) _

/-- **`read_mask_and_tower`** (`rdMaskTower`) with `M`'s expansion asked. -/
def rdMaskTowerOC (g : Geom) (mLimit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) :
    RdO L (Block.MaskOpening × List UInt8) :=
  RdO.bndO (rdRestoreOC (2 * g.maskVec * 16) mLimit expOC) fun mb => RdO.lift (
    match rdMask g mb with
    | .error e => Rd.fail e
    | .ok (m, mrest) =>
      Rd.bnd rdU32 fun len => Rd.bnd (Rd.guard (len = 0 ∨ maxTower < len) "compact A/H opening exceeds limit")
        fun _ => Rd.bnd (rdBytes len) fun tw =>
        Rd.bnd (Rd.guard (mrest ≠ []) "compact opening disagrees with native geometry") fun _ => Rd.ret (m, tw))

theorem rdMaskTowerOC_run (G : QB L → Dig) (g : Geom) (mLimit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) (bs : List UInt8) :
    (rdMaskTowerOC g mLimit expOC maxTower bs).run G = rdMaskTower g mLimit (fun w => (expOC w).run G) maxTower bs := by
  unfold rdMaskTowerOC rdMaskTower
  rw [RdO.run_bndO]
  simp only [rdRestoreOC_run, RdO.run_lift]
  rfl

theorem rdMaskTowerOC_bounded (g : Geom) (mLimit : Except String ℕ)
    (expOC : List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower n : ℕ)
    (hE : ∀ w, (expOC w).Bounded n) (bs : List UInt8) : (rdMaskTowerOC g mLimit expOC maxTower bs).Bounded n := by
  unfold rdMaskTowerOC
  exact RdO.bndO_lift_bounded _ _ n (rdRestoreOC_bounded _ _ _ n hE) bs

/-- **The frame's body** (`rdJBody`) with `M`'s expansion asked at `M`'s root read from the frame. -/
def rdJBodyOC (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) : RdO L (JFrame × Dig) :=
  RdO.bnd (rdJHeader total index bindg start) fun _ =>
  RdO.bnd rdDig fun a => RdO.bnd rdDig fun h => RdO.bnd rdDig fun m =>
  RdO.bnd (rdSlots (g.slots.zip g.terms)) fun slots =>
  RdO.bndO (rdMaskTowerOC g mLimit (expOC m) maxTower) fun mt =>
  RdO.lift (Rd.bnd rdDig fun e => Rd.ret (⟨a, h, m, slots, mt.1, mt.2⟩, e))

theorem rdJBodyOC_run (G : QB L → Dig) (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) (bs : List UInt8) :
    (rdJBodyOC g total index bindg start mLimit expOC maxTower bs).run G
      = rdJBody g total index bindg start mLimit (fun m w => (expOC m w).run G) maxTower bs := by
  unfold rdJBodyOC rdJBody
  simp only [RdO.run_bnd, RdO.run_bndO, RdO.run_lift, rdMaskTowerOC_run]

theorem rdJBodyOC_bounded (g : Geom) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower n : ℕ)
    (hE : ∀ m w, (expOC m w).Bounded n) (bs : List UInt8) :
    (rdJBodyOC g total index bindg start mLimit expOC maxTower bs).Bounded n := by
  unfold rdJBodyOC
  refine RdO.bnd_bounded _ _ n (fun _ _ => RdO.bnd_bounded _ _ n (fun a _ => RdO.bnd_bounded _ _ n
    (fun h _ => RdO.bnd_bounded _ _ n (fun m _ => RdO.bnd_bounded _ _ n (fun slots rest => ?_) _) _) _) _) bs
  exact RdO.bndO_lift_bounded _ _ n (rdMaskTowerOC_bounded g mLimit (expOC m) maxTower n (hE m)) rest

/-- **`BlockFrame::decode`** (`jDecode`) with `M`'s expansion asked. -/
def jDecodeOC (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig) (mLimit : Except String ℕ)
    (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8))) (maxTower : ℕ) (bytes : List UInt8) :
    OC (QB L) Dig (Except String (JFrame × Dig)) :=
  match limit with
  | .error e => .ret (.error e)
  | .ok lim =>
    if lim < bytes.length then .ret (.error "joint classifier block exceeds expected extent")
    else (rdJBodyOC g total index bindg start mLimit expOC maxTower bytes).bind fun x => .ret (
      match x with
      | .error e => .error e
      | .ok (r, rest) =>
        if rest ≠ [] then .error "trailing joint classifier block bytes"
        else if jValidates g maxTower r.1 then .ok r else .error "joint compact block opening shape")

theorem jDecodeOC_run (G : QB L → Dig) (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig)
    (mLimit : Except String ℕ) (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (maxTower : ℕ) (bytes : List UInt8) :
    (jDecodeOC g limit total index bindg start mLimit expOC maxTower bytes).run G
      = jDecode g limit total index bindg start mLimit (fun m w => (expOC m w).run G) maxTower bytes := by
  unfold jDecodeOC jDecode
  rcases limit with e | lim
  · rfl
  · by_cases hl : lim < bytes.length
    · simp only [hl, ↓reduceIte]
      rfl
    · simp only [hl, ↓reduceIte, OC.run_bind, rdJBodyOC_run]
      rfl

theorem jDecodeOC_bounded (g : Geom) (limit : Except String ℕ) (total index : ℕ) (bindg start : Dig)
    (mLimit : Except String ℕ) (expOC : Dig → List UInt8 → OC (QB L) Dig (Except String (List UInt8)))
    (maxTower n : ℕ) (hE : ∀ m w, (expOC m w).Bounded n) (bytes : List UInt8) :
    (jDecodeOC g limit total index bindg start mLimit expOC maxTower bytes).Bounded n := by
  unfold jDecodeOC
  rcases limit with e | lim
  · trivial
  · by_cases hl : lim < bytes.length
    · simp only [hl, ↓reduceIte]
      trivial
    · simp only [hl, ↓reduceIte]
      exact bind_ret_bounded (rdJBodyOC_bounded g total index bindg start mLimit expOC maxTower n hE bytes) _

end Frame

/-! ## 3. The installed block-frame decoder -/

section Inst

variable {L : ℕ} {PublicBlock : Type}

/-- **`BlockWire.decodeInstalledJBlock` as an oracle computation**: `jDecodeOC` at the installed limits with the
expansion `expandOC tag (maskColumns g)`. -/
def decodeInstalledJBlockOC (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks) (binding start : Dig)
    (bytes : List UInt8) : OC (QB L) Dig (Except String (JFrame × Dig)) :=
  jDecodeOC g (jLimit g blocks (k.val + 1) rev2 blockTowerCap) segments (k.val + 1) binding start
    (retainedMaskExtent g) (fun m w => expandOC tag (maskColumns g) m w) blockTowerCap bytes

theorem decodeInstalledJBlockOC_run (G : QB L → Dig) (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks)
    (binding start : Dig) (bytes : List UInt8) :
    (decodeInstalledJBlockOC tag g rev2 k binding start bytes).run G
      = decodeInstalledJBlock (liftH G) tag g rev2 k binding start bytes := by
  unfold decodeInstalledJBlockOC decodeInstalledJBlock
  rw [jDecodeOC_run]
  simp only [expandOC_run]

theorem decodeInstalledJBlockOC_bounded (tag : MTag) (g : Geom) (rev2 : Bool) (k : Fin blocks)
    (binding start : Dig) (bytes : List UInt8) :
    (decodeInstalledJBlockOC (L := L) tag g rev2 k binding start bytes).Bounded ((2 + g.maskPath) * g.maskChecks) :=
  jDecodeOC_bounded _ _ _ _ _ _ _ _ _ _ (fun m w => expandOC_bounded tag (maskColumns g) m w) bytes

/-- **The installed `RunSteps.decodeFrame` as an oracle computation**: the layout guard, block `k`'s installed
decoder (its expansion asked), the core and the tower's bytes. -/
def decFrameOC (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8) (binding start : Dig) :
    OC (QB L) Dig (Option ((Core × Option (List UInt8)) × Dig)) :=
  if V.layoutOk k = true then
    if hk : k < blocks then
      (decodeInstalledJBlockOC V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩ binding start
        bytes).bind fun r => .ret (
          match r with
          | .ok (dec, ending) => some ((jCoreOf dec, some dec.tower), ending)
          | .error _ => none)
    else .ret none
  else .ret none

/-- **The run equation**: the computation returns the installed record's frame decoder, exactly. -/
theorem decFrameOC_run (G : QB L → Dig) (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8)
    (binding start : Dig) :
    (decFrameOC V k bytes binding start).run G = (runStepsPub (liftH G) V).decodeFrame k bytes binding start := by
  rw [runStepsPub_decodeFrame]
  unfold decFrameOC
  by_cases hl : V.layoutOk k = true
  · by_cases hk : k < blocks
    · rw [if_pos hl, dif_pos hk, OC.run_bind, decodeInstalledJBlockOC_run]
      simp only [hl, guard, ↓reduceIte, hk, ↓reduceDIte]
      rcases decodeInstalledJBlock (liftH G) V.maskTag (V.blocksAt k).P.geom (V.blocksAt k).revision2 ⟨k, hk⟩
        binding start bytes with e | ⟨dec, ending⟩
      · rfl
      · rfl
    · rw [if_pos hl, dif_neg hk]
      simp only [hl, guard, ↓reduceIte, hk, ↓reduceDIte]
      rfl
  · rw [if_neg hl]
    simp only [hl, guard, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **The budget**: at most the expansion's `(2 + maskPath) · maskChecks` at block `k`'s geometry. -/
theorem decFrameOC_bounded (V : PublicInstance PublicBlock) (k : ℕ) (bytes : List UInt8) (binding start : Dig) :
    (decFrameOC (L := L) V k bytes binding start).Bounded
      ((2 + (V.blocksAt k).P.geom.maskPath) * (V.blocksAt k).P.geom.maskChecks) := by
  unfold decFrameOC
  split_ifs with hl hk
  · exact bind_ret_bounded (decodeInstalledJBlockOC_bounded (L := L) V.maskTag (V.blocksAt k).P.geom
      (V.blocksAt k).revision2 ⟨k, hk⟩ binding start bytes) _
  · trivial
  · trivial

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- An expansion asking one query (the 32-byte zero message), returning the empty records. -/
def exp1 : List UInt8 → OC (QB 64) Dig (Except String (List UInt8)) := fun _ =>
  .ask (none, ⟨List.replicate 32 0, by simp⟩) fun _ => .ret (.ok [])

/-- **The restore reader asks its expansion**: on the four-byte length `1` and the one-byte record, with a one-query
expansion, it is NOT bounded by `0`. -/
theorem rdRestoreOC_asks : ¬ (rdRestoreOC (L := 64) 0 (.ok 1) exp1 [1, 0, 0, 0, 0]).Bounded 0 := by
  intro h
  unfold rdRestoreOC at h
  simp only [RdO.bnd, rdBytes, Rd.bnd, rdU32, Rd.ret, Rd.guard, exp1] at h
  exact h

/-- **A reader refused before its expansion asks nothing**: the limit refuses. -/
theorem rdRestoreOC_refused0 : (rdRestoreOC (L := 64) 0 (.error "x") exp1 [1, 0, 0, 0, 0]).Bounded 0 := trivial

/-- The component's non-vacuity (gate convention): the restore reader with a one-query expansion is bounded by `1`
and not by `0` on a frame reaching its expansion. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (rdRestoreOC (L := 64) 0 (.ok 1) exp1 [1, 0, 0, 0, 0]).Bounded 1
    ∧ ¬ (rdRestoreOC (L := 64) 0 (.ok 1) exp1 [1, 0, 0, 0, 0]).Bounded 0

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, rdRestoreOC_bounded 0 (.ok 1) exp1 1 (fun _ _ => trivial) _, rdRestoreOC_asks⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.DecOC

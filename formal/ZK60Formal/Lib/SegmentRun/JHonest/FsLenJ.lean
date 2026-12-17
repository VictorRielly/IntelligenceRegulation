/-
Item 4 of the J8 lane record, the functional count after the loop: J's honest slot loop leaves exactly the stage's
`nFunctionals` mask functionals (`acc.fs ++ acc.hostFs`), at IN-C, at every block and at OUT-C.

* `jStSlotProve_fs`: J's routed slot adds `slotFuncInc (kind s)` functionals (`HonestShield.slotProve_ok_struct`; J's
  claim transition changes only the claims).
* **`advance_fs`**, **`loop_fs`**: through the loop the count grows by `HonestShield.famFuncInc` of the slot kinds.
* **`inc_fs`** / **`inc_fs_J`** (`8`), **`outc_fs`** / **`outc_fs_J`** (`14`), **`blk_fs_J`** (`34`): at the stages, from
  an empty start.

Non-vacuity: the IN-C schedule (four standalone slots, no host) gives `8 = 4 · 2`, the OUT-C schedule `14`; failure
control: a private slot adds one functional, not two.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ
import ZK60Formal.Lib.SegmentRun.JHonest.BlkWireJ

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JHonest.FsLenJ

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestClassify (SlotData slotProve)
open ZK60.HonestShield (slotProve_ok_struct slotFuncInc famFuncInc)
open ZK60.RunShape ZK60.RunShape.Shield ZK60.RunShape.ShieldU1
open ZK60.ProtocolClassify (shdP_slotKind)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.OwnedSchedule
open ZK60.Lib.SegmentRun.JHonest.InstalledCover28Base (inInstanceV outInstanceV cfgAlgs)
open ZK60.Lib.SegmentRun.JHonest.BlkWireJ (blkP_eq)

/-! ## 1. One slot, one step -/

/-- **J's routed slot adds `slotFuncInc (kind s)` functionals.** -/
theorem jStSlotProve_fs (H : HIn → Dig) (P' : BlockParams) (D' : SlotData P') (sl : Option Lane) (s : ℕ)
    (hist : Hist) (acc : Acc) (t : Tr) (out : SlotProof × SlotRec × Acc × List (Lane × TermClaim) × Tr)
    (h : jStSlotProve H P' D' sl s hist acc t = .ok out) :
    (out.2.2.1.fs ++ out.2.2.1.hostFs).length = (acc.fs ++ acc.hostFs).length + slotFuncInc (P'.kind s) := by
  unfold jStSlotProve at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i sp₁ r₁ a₁ t₁ hslot
      obtain ⟨_, _, _, _, _, _, _, _, _, hfs, _⟩ := slotProve_ok_struct H P' D' s hist acc t sp₁ r₁ a₁ t₁ hslot
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          exact hfs

section Loop

variable (H : HIn → Dig) (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane)
  (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s))) (prepared : PreparedPairSource) (stage : Stage)
  (beta gamma alpha : Fp2)

open private advance_noPair advance_withPair appendSlot from ZK60Formal.Lib.SegmentRun.JHonest.OwnedSchedule

/-- **One step of the loop** adds the slot's functionals. -/
theorem advance_fs (s : ℕ) (before next : SlotCursor) (sp : SlotProof)
    (h : advance H P elog sel D prepared stage beta gamma alpha s before = .ok (sp, next)) :
    (next.acc.fs ++ next.acc.hostFs).length =
      (before.acc.fs ++ before.acc.hostFs).length + slotFuncInc ((atLog P (elog s)).kind s) := by
  cases hsel : sel s with
  | none =>
    obtain ⟨r, hr, hout⟩ := advance_noPair H P elog sel D prepared stage beta gamma alpha s before next sp hsel h
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    exact jStSlotProve_fs H _ _ none s _ _ _ r hr
  | some lane =>
    obtain ⟨z, hz, hout⟩ := advance_withPair H P elog sel D prepared stage beta gamma alpha s lane before next sp
      hsel h
    obtain ⟨pair, -, hj, -⟩ := OwnedSlot.proveOwnedSlot_trace H (atLog P (elog s)) (D s)
      (OwnedSlot.sourcePlane prepared before.pairs.next) stage lane s (histOf beta gamma alpha before.recs)
      before.acc before.tr before.pairs before.census z hz
    have hn := congrArg Prod.snd hout
    change next = _ at hn
    rw [hn]
    exact jStSlotProve_fs H _ _ (some lane) s _ _ _ _ hj

/-- **Through the loop** the count grows by `famFuncInc` of the slot kinds. -/
theorem loop_fs : ∀ (n s : ℕ) (cur cur1 : SlotCursor) (slots : List SlotProof),
    proveLoop H P elog sel D prepared stage beta gamma alpha n s cur = .ok (slots, cur1) →
    (cur1.acc.fs ++ cur1.acc.hostFs).length =
      (cur.acc.fs ++ cur.acc.hostFs).length + famFuncInc (fun s => atLog P (elog s)) n s
  | 0, s, cur, cur1, slots, h => by
    simp only [proveLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [famFuncInc, Nat.add_zero]
  | n + 1, s, cur, cur1, slots, h => by
    simp only [proveLoop, ZK60.ProtocolClassify.ex_bind_ok_iff] at h
    obtain ⟨⟨sp, next⟩, hf, ⟨tail, last⟩, hr, heq⟩ := h
    simp only [Except.ok.injEq, Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    rw [loop_fs n (s + 1) next last tail hr, advance_fs H P elog sel D prepared stage beta gamma alpha s cur next sp hf,
      famFuncInc]
    omega

end Loop

/-! ## 2. At the stages -/

/-- The IN-C slot kinds give the layout's `nFunctionals` (`8`). -/
theorem inc_famFuncInc (V : IncV) (cx : IncCtx) :
    famFuncInc (fun s => atLog (V.bp cx) (incElog V.pub V.geo.bLogN s)) 4 0 = V.lay.nFunctionals := rfl

/-- The OUT-C slot kinds give the layout's `nFunctionals` (`14`). -/
theorem outc_famFuncInc (V : OutcV) :
    famFuncInc (fun _ => atLog V.bp V.bp.endpointLogN) 8 0 = V.lay.nFunctionals := rfl

/-- **IN-C's functional count after the honest loop.** -/
theorem inc_fs (H : HIn → Dig) (V : IncV) (cx : IncCtx)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (V.bp cx) (incElog V.pub V.geo.bLogN s))) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hF0 : cur0.acc.fs = []) (hH0 : cur0.acc.hostFs = [])
    (hl : proveLoop H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 4 0 cur0 =
      .ok (slots, cur1)) :
    (cur1.acc.fs ++ cur1.acc.hostFs).length = V.lay.nFunctionals := by
  rw [loop_fs H (V.bp cx) (incElog V.pub V.geo.bLogN) jIncSel D prepared .inC b g a 4 0 cur0 cur1 slots hl, hF0, hH0,
    inc_famFuncInc]
  simp only [List.append_nil, List.length_nil, Nat.zero_add]

/-- At J's IN-C instance. -/
theorem inc_fs_J (P : NativeWiring.ShieldInstance) (cx : IncCtx)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub
      (inInstanceV P).geo.bLogN s)))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hF0 : cur0.acc.fs = []) (hH0 : cur0.acc.hostFs = [])
    (hl : proveLoop P.H ((inInstanceV P).bp cx) (incElog (inInstanceV P).pub (inInstanceV P).geo.bLogN) jIncSel D
      prepared .inC b g a 4 0 cur0 = .ok (slots, cur1)) :
    (cur1.acc.fs ++ cur1.acc.hostFs).length = (inInstanceV P).lay.nFunctionals :=
  inc_fs P.H (inInstanceV P) cx D prepared b g a cur0 cur1 slots hF0 hH0 hl

/-- **OUT-C's functional count after the honest loop.** -/
theorem outc_fs (H : HIn → Dig) (V : OutcV)
    (D : (s : ℕ) → Fp2 → SlotData (atLog V.bp V.bp.endpointLogN)) (prepared : PreparedPairSource)
    (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hF0 : cur0.acc.fs = []) (hH0 : cur0.acc.hostFs = [])
    (hl : proveLoop H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a 8 0 cur0 =
      .ok (slots, cur1)) :
    (cur1.acc.fs ++ cur1.acc.hostFs).length = V.lay.nFunctionals := by
  rw [loop_fs H V.bp (fun _ => V.bp.endpointLogN) jOutcSel D prepared .outC b g a 8 0 cur0 cur1 slots hl, hF0, hH0,
    outc_famFuncInc]
  simp only [List.append_nil, List.length_nil, Nat.zero_add]

/-- At J's OUT-C instance. -/
theorem outc_fs_J (P : NativeWiring.ShieldInstance)
    (D : (s : ℕ) → Fp2 → SlotData (atLog (outInstanceV P).bp (outInstanceV P).bp.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hF0 : cur0.acc.fs = []) (hH0 : cur0.acc.hostFs = [])
    (hl : proveLoop P.H (outInstanceV P).bp (fun _ => (outInstanceV P).bp.endpointLogN) jOutcSel D prepared .outC
      b g a 8 0 cur0 = .ok (slots, cur1)) :
    (cur1.acc.fs ++ cur1.acc.hostFs).length = (outInstanceV P).lay.nFunctionals :=
  outc_fs P.H (outInstanceV P) D prepared b g a cur0 cur1 slots hF0 hH0 hl

/-- **Block `k`'s functional count after the honest loop** (`34`). -/
theorem blk_fs_J (P : NativeWiring.ShieldInstance) (hR : ShieldU1Run P.statement) (k : Fin blocks)
    (D : (s : ℕ) → Fp2 → SlotData (atLog ((cfgAlgs P).middle k).P ((cfgAlgs P).middle k).P.endpointLogN))
    (prepared : PreparedPairSource) (b g a : Fp2) (cur0 cur1 : SlotCursor) (slots : List SlotProof)
    (hF0 : cur0.acc.fs = []) (hH0 : cur0.acc.hostFs = [])
    (hl : proveLoop P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN)
      (Blk.selected k.val) D prepared (.block k.val) b g a 23 0 cur0 = .ok (slots, cur1)) :
    (cur1.acc.fs ++ cur1.acc.hostFs).length = ((cfgAlgs P).middle k).P.nFunctionals := by
  rw [loop_fs P.H ((cfgAlgs P).middle k).P (fun _ => ((cfgAlgs P).middle k).P.endpointLogN) (Blk.selected k.val) D
    prepared (.block k.val) b g a 23 0 cur0 cur1 slots hl, hF0, hH0]
  have hkind : ∀ s, ((cfgAlgs P).middle k).P.kind s = shdP_slotKind s := by
    intro s
    rw [blkP_eq P hR k]
    rfl
  have hnf : ((cfgAlgs P).middle k).P.nFunctionals = 34 := by
    rw [blkP_eq P hR k]
    rfl
  rw [hnf]
  simp only [famFuncInc, hkind, List.append_nil, List.length_nil]
  decide

/-! ## Non-vacuity -/

/-- Non-vacuity. Fixture: the IN-C and OUT-C slot kinds; their `slotFuncInc` sums are `8` and `14`, matching the
layout formula (one functional per slot, one more per standalone slot, one per host entry). Failure control: a private
slot adds one functional, not two. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := List SlotKind × List SlotKind
  premises x := x = ([.standalone, .standalone, .standalone, .standalone],
    [.standalone, .priv, .host, .priv, .host, .standalone, .standalone, .standalone])
  honestAccepts x := (x.1.map slotFuncInc).sum = 8 ∧ (x.2.map slotFuncInc).sum = 14 ∧ slotFuncInc .priv ≠ 2

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨_, rfl, ?_⟩
  exact ⟨by decide, by decide, by decide⟩

end ZK60.Lib.SegmentRun.JHonest.FsLenJ

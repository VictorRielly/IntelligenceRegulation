/-
Order b1 (b) of the J8 lane record (FINDING 12 ruling (a)), OUT-C: **one OUT-C retained group round trip at any leaf
rule.**

The twins of `RetainedFrontier`'s private `nativeRoot_encColumn` and of `RetainedFrontier.packOut_restores` at the
leaf-rule writer and reader (`LeafRuleProver.packOutR lr` / `expandOutR lr`). Each statement and proof is its
original's with the leaf replaced by `LeafRuleExec.colLeafR lr`; the leaf-free private helpers of `RetainedFrontier`
are used as they are, and the payload reader, the retained round trip and the byte bound are the tower lane's
leaf-generic `TowerPackR2.payloadLeafR_enc`, `expandR_of_packR`, `pack_within_native_extentR`.

* `nativeRootR_encColumn`: the writer's root of an encoded column is its leaf-rule path climb;
* **`packOutR_restores`**: when `packOutR lr` succeeds on a group whose first column climbs to `root` under the leaf
  rule, the OUT-C retained reader with `expandOutR lr` restores the group's ordinary bytes.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at the toy oracle, the writer's root of a one-column depth-`0` record is
the column's v2 leaf; failure control: it is not the column's v1 leaf.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.TowerPackR2

set_option autoImplicit false

namespace ZK60.Lib.SegmentRun.JHonest.FrontierRJ

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV
open ZK60.Lib.SegmentRun.JHonest.RetainedFrontier
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule lrV1 lrV2 colLeafR toyH toyDig)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleProver (nativeRootR packOutR expandOutR)
open ZK60.Lib.SegmentRun.JHonest.TowerPackR2 (payloadLeafR_enc expandR_of_packR pack_within_native_extentR)
open ZK60.Lib (NonVacuitySpec NonVacuityWitness)
open private nativeTake nativeDig rdPosition rdRecord nativeTake_enc nativeDig_enc flatMap_toBytes_len rdPosition_enc
  rdU32_leBytes jOutColumnsLimit_depth from ZK60Formal.Lib.SegmentRun.JHonest.RetainedFrontier

theorem nativeRootR_encColumn (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (D : Columns)
    (c : Column) (hcan : ColCanon c) (hj : c.j < 2 ^ D.depth) (hd : 2 ^ D.depth ≤ 2 ^ 64)
    (hrows : c.col.length = D.rows) (hpath : c.path.length = D.depth) (rest : List UInt8) :
    nativeRootR lr H tag D (encColumn c ++ rest) =
      .ok (foldPath H tag (colLeafR lr H tag c.col c.salt) c.j c.path) := by
  have hpayLen : (c.col.flatMap Fp.toBytes ++ c.salt.toList).length = 8 * D.rows + 32 := by
    rw [List.length_append, flatMap_toBytes_len, hrows]
    exact congrArg (8 * D.rows + ·) c.salt.2
  have hpathRd : rdMany nativeDig D.depth (c.path.flatMap (fun d => d.toList) ++ rest) =
      .ok (c.path, rest) := by
    have h := rdMany_enc (r := nativeDig) (enc := fun d : Dig => d.toList) (P := fun _ => True)
      (fun d r _ => nativeDig_enc d r) c.path rest (fun _ _ => trivial)
    simpa [hpath] using h
  have hrec : rdRecord D (encColumn c ++ rest) =
      .ok ((c.j, c.col.flatMap Fp.toBytes ++ c.salt.toList, c.path), rest) := by
    have heq : encColumn c ++ rest =
        le64 (UInt64.ofNat c.j) ++ ((c.col.flatMap Fp.toBytes ++ c.salt.toList) ++
          (c.path.flatMap (fun d => d.toList) ++ rest)) := by
      simp [encColumn, List.append_assoc]
    rw [heq]
    unfold rdRecord
    rw [Rd.bnd_of_ok (rdPosition_enc D c.j hj hd _),
      Rd.bnd_of_ok (nativeTake_enc _ _ (8 * D.rows + 32) hpayLen),
      Rd.bnd_of_ok hpathRd]
    rfl
  unfold nativeRootR
  simp only [hrec, payloadLeafR_enc lr H tag D c hcan hrows, Bind.bind, Except.bind, pure, Except.pure, colLeafR]


/-- Parametric roundtrip for one OUT-C retained opening group (`i ∈ {0, 1, 2}`):
if `packOut` succeeds on `clearBytes ++ (encColumn c ++ restCols)` where `c` is a canonical
shaped column whose Merkle path folds to `root`, then `jOutRetainedRead` with `expandOut`
under `root` restores the exact ordinary bytes for every trailing suffix. -/
theorem packOutR_restores (lr : LeafRule) (H : HIn → Dig) (tag : MTag) (g : StageGeom) (i : ℕ)
    (d : Columns) (hd : outColumns g i = some d)
    (clearBytes restCols compact : List UInt8) (c : Column) (root : Dig)
    (hclr : clearBytes.length = outClearLen g i)
    (hcan : ColCanon c) (hj : c.j < 2 ^ d.depth) (hrows : c.col.length = d.rows)
    (hpath : c.path.length = d.depth)
    (hroot : foldPath H tag (colLeafR lr H tag c.col c.salt) c.j c.path = root)
    (hp : packOutR lr H tag g i (clearBytes ++ (encColumn c ++ restCols)) = .ok compact) :
    ∀ suffix, OutWire.jOutRetainedRead g (expandOutR lr H tag g) i root.toList (compact ++ suffix) =
      .ok (clearBytes ++ (encColumn c ++ restCols), suffix) := by
  intro suffix
  unfold packOutR at hp
  rw [hd] at hp
  simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
  obtain ⟨d', h1, extent, hext, ⟨head, native⟩, htake, hp⟩ := hp
  have hdEq : d = d' := Except.ok.inj h1
  subst hdEq
  have htake' : nativeTake (outClearLen g i) (clearBytes ++ (encColumn c ++ restCols)) =
      .ok (clearBytes, encColumn c ++ restCols) :=
    nativeTake_enc clearBytes (encColumn c ++ restCols) (outClearLen g i) hclr
  change nativeTake (outClearLen g i) (clearBytes ++ (encColumn c ++ restCols)) = .ok (head, native) at htake
  rw [htake'] at htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj htake)
  split at hp
  · cases hp
  · simp only [ZK60.ProtocolClassify.ex_bind_ok_iff] at hp
    obtain ⟨r0, hr0, packed, hpack, hp⟩ := hp
    split at hp
    · cases hp
    · rename_i h32
      have hcompact : compact = clearBytes ++ leBytes 4 packed.length ++ packed := by
        simpa [pure, Except.pure] using (Except.ok.inj hp).symm
      have hd64 := jOutColumnsLimit_depth d.count d.rows d.depth extent hext
      have hr0' := nativeRootR_encColumn lr H tag d c hcan hj hd64 hrows hpath restCols
      rw [hr0', hroot] at hr0
      have hrEq : root = r0 := Except.ok.inj hr0
      subst hrEq
      have hcap := pack_within_native_extentR lr H tag d root (encColumn c ++ restCols) packed extent hext hpack
      have hexp := expandR_of_packR lr H tag d root (encColumn c ++ restCols) packed hpack
      have hlt32 : packed.length < 2 ^ 32 := Nat.lt_of_not_ge h32
      have hmatch : i = 0 ∨ i = 1 ∨ i = 2 := by
        cases i with
        | zero => exact Or.inl rfl
        | succ n =>
          cases n with
          | zero => exact Or.inr (Or.inl rfl)
          | succ m =>
            cases m with
            | zero => exact Or.inr (Or.inr rfl)
            | succ _ => simp [outColumns] at hd
      rw [hcompact]
      simp only [List.append_assoc]
      rcases hmatch with rfl | rfl | rfl
      · simp only [outColumns, Option.some.injEq] at hd
        subst hd
        simp only [outClearLen] at hclr
        simp only [OutWire.jOutRetainedRead, ZK60.J.Blk.rdRestore, hext]
        rw [Rd.bnd_of_ok (rdBytes_enc clearBytes _ _ hclr),
          Rd.bnd_of_ok (rdU32_leBytes packed.length hlt32 _),
          Rd.bnd_of_ok (Rd.guard_enc (c := extent < packed.length) _ (Nat.not_lt.mpr hcap)),
          Rd.bnd_of_ok (rdBytes_enc packed suffix _ rfl)]
        simp [expandOutR, outColumns, digOf?_toList, hexp, Bind.bind, Except.bind]
      · simp only [outColumns, Option.some.injEq] at hd
        subst hd
        simp only [outClearLen] at hclr
        simp only [OutWire.jOutRetainedRead, ZK60.J.Blk.rdRestore, hext]
        rw [Rd.bnd_of_ok (rdBytes_enc clearBytes _ _ hclr),
          Rd.bnd_of_ok (rdU32_leBytes packed.length hlt32 _),
          Rd.bnd_of_ok (Rd.guard_enc (c := extent < packed.length) _ (Nat.not_lt.mpr hcap)),
          Rd.bnd_of_ok (rdBytes_enc packed suffix _ rfl)]
        simp [expandOutR, outColumns, digOf?_toList, hexp, Bind.bind, Except.bind]
      · simp only [outColumns, Option.some.injEq] at hd
        subst hd
        simp only [outClearLen] at hclr
        simp only [OutWire.jOutRetainedRead, ZK60.J.Blk.rdRestore, hext]
        rw [Rd.bnd_of_ok (rdBytes_enc clearBytes _ _ hclr),
          Rd.bnd_of_ok (rdU32_leBytes packed.length hlt32 _),
          Rd.bnd_of_ok (Rd.guard_enc (c := extent < packed.length) _ (Nat.not_lt.mpr hcap)),
          Rd.bnd_of_ok (rdBytes_enc packed suffix _ rfl)]
        simp [expandOutR, outColumns, digOf?_toList, hexp, Bind.bind, Except.bind]

/-! ## Non-vacuity -/

/-- The fixture column: index `0`, one zero word, salt `toyDig 1`, no path. -/
def fxColFR : Column := ⟨0, [Fp.zero], toyDig 1, []⟩

/-- The fixture columns: one column of one row, depth `0`. -/
def fxDFR : Columns := ⟨1, 1, 0⟩

/-- Non-vacuity. Fixture: a leaf rule; premise: it is `lrV2`; conclusion: the writer's root of the encoded fixture
column is its leaf-rule leaf (`nativeRootR_encColumn`), and (failure control) not the v1 leaf. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := LeafRule
  premises lr := lr = lrV2
  honestAccepts lr := nativeRootR lr toyH MTag.legacy fxDFR (encColumn fxColFR) = .ok (colLeafR lr toyH MTag.legacy [Fp.zero] (toyDig 1))
    ∧ colLeafR lr toyH MTag.legacy [Fp.zero] (toyDig 1) ≠ colLeafR lrV1 toyH MTag.legacy [Fp.zero] (toyDig 1)

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨lrV2, rfl, ?_, ?_⟩
  · have h := nativeRootR_encColumn lrV2 toyH MTag.legacy fxDFR fxColFR (fun x hx => by
      simp [fxColFR] at hx; subst hx; decide) (by decide) (by decide) rfl rfl []
    exact h
  · decide +kernel

end ZK60.Lib.SegmentRun.JHonest.FrontierRJ

/-
D102 step 7, lane J7 closure, the installed per-block instance's ports, part 4: **`hPoly4`, the table side's
`SlotEvalN` with the zero `M` semantics** (the open premise of `EvJ4.jcHEval4`), and `hEval` with it.

The existing `polyS_slotEvalN` (`BlockDefinePoly.lean`) asks its `hcs` (the claim semantics IS `claimSem` of the
committed matrices) at EVERY commitment and EVERY claim. At J's four-cut instance the claim semantics is `withIO4`: on
`.inp`/`.out` it is J's `ioSem`, which reads a claim of any shape other than three parts as `0` (`jcIoSem_short`), so
asking `ioSem = claimSem` at every claim would ask the IO matrix's `claimSem` to vanish on every such claim. What the
slot's terminal reads is only the claims the slot PUSHES (`slotClaimList` of a defined slot's tables): this file states
the agreement there.

* `JcClaimsAgree`: two claim semantics agree on every claim a defined slot can push; `jcClaimsAgree_refl`;
* **`jcSlotEvalN_congr`**: `SlotEvalN` transfers along such an agreement (it reads the claim semantics only through the
  pushed claims' truth);
* **`jcPolyS_slotEvalN`**: `polyS_slotEvalN` with `hcs` weakened to the pushed claims;
* **`jcHPoly4`** (`hPoly4` of `jcHEval4`) and **`jcHEval4_polyS`** (`JcBlk4N.hEval` with the table side `polyS` of a
  checked program);
* `JcIOAgree`, **`jcAgree_withIO4`**: at `csX4 = withIO4 U ev k csAH4 Xc4`, the agreement splits into the A/H part
  (`hAH`: `csAH4` is `claimSem` of the data's A and H matrices; the tower-link item `csX` on `.a`/`.h`) and the IO part
  (`hIO`: on the pushed `.inp`/`.out` claims, `ioSem` of J's matrix at the block's sites is `claimSem` of the data's IO
  matrices, an identity between two adversary-free readings of J's matrix; it holds for an `ev` that is the claims'
  multilinear reading and IO matrices laid out from J's planes, owed with `ev`, J2/J5);
* **`jcInst_defProg`**, **`jcInst_defProg4`**: at installed J every block's `define` runs a checked program
  (`progW16 (cfgShieldU1 cnA cnM) ioIn ioOut`, `progW16_shieldU1_okP`), so `hdef` and `hprog` are discharged.

Added premises, named and strictly weaker than the field: `hag` (or `hAH` and `hIO`), adversary-free; `hdef`/`hprog`
are discharged at installed J.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `jcClaimsAgree_refl`; `jcBuildClaim_parts` (a pushed claim of a
one-slice private table has exactly three parts: the branch `ioSem` reads); and the failure fixture `jcIoSem_short`
(`ioSem` reads a claim without parts as `0`, whatever J's matrix: the agreement cannot be asked at every claim).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.EvJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.InstGeo
import ZK60Formal.BlockDefineW16Shield
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.J
open ZK60.J.Run
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Pfx
open ZK60.Lib.SegmentRun.JRunSoundClosure.InstGeo
open ZK60.B6b.TowerExec (BlockCfg FirstBlock Role)
open ZK60.Circuit (gP GF)

/-! ## 1. Agreement on the pushed claims -/

section Agree

variable {K : Type} [Field K] [Algebra GF K]

/-- **Two claim semantics agree on every claim a defined slot can push** (`slotClaimList` of the tables of any
successful `define`, at any point, mask challenges and terms). -/
def JcClaimsAgree (P : BlockParams) (cs cs' : Cm → Block.ZClaim → K) : Prop :=
  ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define j hist dr = .ok df →
    ∀ (rho es terms : List Fp2), ∀ q ∈ slotClaimList P rho es terms df.tabs 0, cs q.1 q.2 = cs' q.1 q.2

theorem jcClaimsAgree_refl (P : BlockParams) (cs : Cm → Block.ZClaim → K) : JcClaimsAgree P cs cs :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- **`SlotEvalN` transfers along an agreement on the pushed claims**: it reads the claim semantics only through the
truth of the slot's pushed claims. -/
theorem jcSlotEvalN_congr {U : K} {P : BlockParams} {cs cs' : Cm → Block.ZClaim → K} {ms : List (ℕ × List Fp2) → K}
    {f : (k : ℕ) → Seen → (Fin ((slotShape P k).1 + (slotShape P k).2.1) → K) → K}
    (hag : JcClaimsAgree P cs cs') (h : SlotEvalN U P cs' ms f) : SlotEvalN U P cs ms f := by
  intro core bga rs k r sp df vals rhoFull hsp hr hk hdf hrl hrc hsc hrho hes hvals htrue
  exact h core bga rs k r sp df vals rhoFull hsp hr hk hdf hrl hrc hsc hrho hes hvals
    (fun q hq => (hag k _ _ df hdf r.rho r.es sp.terms q hq).symm.trans (htrue q hq))

/-- **`polyS_slotEvalN` with `hcs` on the pushed claims only.** -/
theorem jcPolyS_slotEvalN (U : K) (hU : U ^ 2 = algebraMap GF K 7) (P : BlockParams) (D : CmData K P)
    (prog : List SlotS) (pubs : PubTabs) (cs : Cm → Block.ZClaim → K)
    (hag : JcClaimsAgree P cs (fun cm z => Link.claimSem U (D.rows cm) (rowLog P cm) (D.Q cm) (D.X cm) z))
    (hdef : P.define = defineS prog pubs) (hprog : progOKb (rowLog P) prog P.geom.slots = true) :
    SlotEvalN U P cs (fun _ => 0) (polyS U P D prog pubs) :=
  jcSlotEvalN_congr hag (polyS_slotEvalN U hU P D prog pubs _ (fun _ _ => rfl) hdef hprog)

end Agree

/-! ## 2. `hPoly4` and `hEval` at the four-cut instance -/

section Four

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
variable {SrcC FP : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}

/-- **`hPoly4` of `jcHEval4`**: the table side `polyS` of a checked program over four-cut data `Dof4` meets
`SlotEvalN` with the zero `M` semantics, when the instance's claim semantics agrees with `claimSem` of `Dof4` on the
pushed claims. -/
theorem jcHPoly4 (U : K) (hU : U ^ 2 = algebraMap GF K 7) (bi : BlkInst4 K L SrcC FP S Lay)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P)
    (prog : List SlotS) (pubs : PubTabs) (hdef : bi.jp.P.define = defineS prog pubs)
    (hprog : progOKb (rowLog bi.jp.P) prog bi.jp.P.geom.slots = true)
    (hag : ∀ cu c4 jr rt, JcClaimsAgree bi.jp.P (bi.csX4 cu c4 jr rt) (fun cm z =>
      Link.claimSem U ((Dof4 cu c4 jr rt).rows cm) (rowLog bi.jp.P cm) ((Dof4 cu c4 jr rt).Q cm)
        ((Dof4 cu c4 jr rt).X cm) z)) :
    ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (fun _ => 0)
      (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs) :=
  fun cu c4 jr rt => jcPolyS_slotEvalN U hU bi.jp.P (Dof4 cu c4 jr rt) prog pubs _ (hag cu c4 jr rt) hdef hprog

/-- **`JcBlk4N.hEval` with the table side `polyS` of a checked program** (`jcHEval4` with `hPoly4 := jcHPoly4`). -/
theorem jcHEval4_polyS (U : K) (hU : U ^ 2 = algebraMap GF K 7)
    (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (bi : BlkInst4 K L SrcC FP S Lay)
    (R : Cuts3 L → RootsO → ℕ → ℕ → K) (Wd : ℕ)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P)
    (prog : List SlotS) (pubs : PubTabs)
    (hF4 : ∀ cu c4 jr rt, bi.F4 cu c4 jr rt = maskedF U (R cu rt) bi.jp.P (polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs))
    (hlin : ∀ cu rt, MLin U (bi.msX cu rt) (R cu rt) Wd)
    (hN : ∀ j, j < bi.jp.P.geom.slots.length → 0 < (slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1
      ∧ ((slotShape bi.jp.P j).1 + (slotShape bi.jp.P j).2.1) * (slotShape bi.jp.P j).2.2 + 2 ≤ Wd)
    (hdef : bi.jp.P.define = defineS prog pubs)
    (hprog : progOKb (rowLog bi.jp.P) prog bi.jp.P.geom.slots = true)
    (hag : ∀ cu c4 jr rt, JcClaimsAgree bi.jp.P (bi.csX4 cu c4 jr rt) (fun cm z =>
      Link.claimSem U ((Dof4 cu c4 jr rt).rows cm) (rowLog bi.jp.P cm) ((Dof4 cu c4 jr rt).Q cm)
        ((Dof4 cu c4 jr rt).X cm) z)) :
    ∀ cu c4 jr rt, SlotEvalN U bi.jp.P (bi.csX4 cu c4 jr rt) (bi.msX cu rt) (bi.F4 cu c4 jr rt) :=
  EvJ4.jcHEval4 U hU hbij bi R Wd (fun cu c4 jr rt => polyS U bi.jp.P (Dof4 cu c4 jr rt) prog pubs) hF4 hlin hN
    (jcHPoly4 U hU bi Dof4 prog pubs hdef hprog hag)

/-- **The IO half of the agreement**: on every pushed `.inp` (`.out`) claim, J's `ioSem` of the matrix `X` at block
`k`'s input (output) site is `claimSem` of the data's `.inp` (`.out`) matrix. -/
def JcIOAgree (U : K) (P : BlockParams) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (X : ℕ → K) (D : CmData K P) :
    Prop :=
  ∀ (j : ℕ) (hist : Hist) (dr : List Fp2) (df : SlotDef), P.define j hist dr = .ok df →
    ∀ (rho es terms : List Fp2), ∀ q ∈ slotClaimList P rho es terms df.tabs 0,
      (q.1 = .inp → ioSem U ev X (2 * k + 1) q.2
        = Link.claimSem U (D.rows .inp) (rowLog P .inp) (D.Q .inp) (D.X .inp) q.2)
      ∧ (q.1 = .out → ioSem U ev X (2 * (k + 1)) q.2
        = Link.claimSem U (D.rows .out) (rowLog P .out) (D.Q .out) (D.X .out) q.2)

/-- **The agreement at `csX4 = withIO4 …`**: from the A/H part (`hAH`, every claim) and the IO part (`hIO`, the
pushed claims). -/
theorem jcAgree_withIO4 (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (k : ℕ) (bi : BlkInst4 K L SrcC FP S Lay)
    (csAH4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → Cm → Block.ZClaim → K)
    (Xc4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → ℕ → K)
    (hcs : bi.csX4 = withIO4 U ev k csAH4 Xc4)
    (Dof4 : Cuts3 L → List (QB L × Dig) → Option (List UInt8) → RootsO → CmData K bi.jp.P)
    (hAH : ∀ cu c4 jr rt z,
      csAH4 cu c4 jr rt .a z = Link.claimSem U ((Dof4 cu c4 jr rt).rows .a) (rowLog bi.jp.P .a)
          ((Dof4 cu c4 jr rt).Q .a) ((Dof4 cu c4 jr rt).X .a) z
      ∧ csAH4 cu c4 jr rt .h z = Link.claimSem U ((Dof4 cu c4 jr rt).rows .h) (rowLog bi.jp.P .h)
          ((Dof4 cu c4 jr rt).Q .h) ((Dof4 cu c4 jr rt).X .h) z)
    (hIO : ∀ cu c4 jr rt, JcIOAgree U bi.jp.P ev k (Xc4 cu c4 jr rt) (Dof4 cu c4 jr rt)) :
    ∀ cu c4 jr rt, JcClaimsAgree bi.jp.P (bi.csX4 cu c4 jr rt) (fun cm z =>
      Link.claimSem U ((Dof4 cu c4 jr rt).rows cm) (rowLog bi.jp.P cm) ((Dof4 cu c4 jr rt).Q cm)
        ((Dof4 cu c4 jr rt).X cm) z) := by
  intro cu c4 jr rt j hist dr df hdf rho es terms q hq
  have hio := hIO cu c4 jr rt j hist dr df hdf rho es terms q hq
  rw [hcs]
  obtain ⟨c, z⟩ := q
  cases c with
  | a => exact (hAH cu c4 jr rt z).1
  | h => exact (hAH cu c4 jr rt z).2
  | inp => exact hio.1 rfl
  | out => exact hio.2 rfl

end Four

/-! ## 3. At J's installed parameters: every block's `define` runs a checked program -/

section Inst

variable {SrcC FP : Type}
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
  (srcEval : ℕ → List Block.ZClaim → List Block.ZClaim → Block.ZClaim → Option SrcC) (tags : Role → MTag)
  (kOpen : Dig) (nttLog : ℕ) (first : SrcC → FirstBlock FP)

/-- **`hdef` and `hprog` at installed J**: block `k`'s `define` is `defineS` of W16R2's Shieldstral program at the
block's layer counts, and that program passes its check. -/
theorem jcInst_defProg (k : ℕ) : ∃ (cnA cnM : ℕ) (pubs : PubTabs),
    (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.define
        = defineS (DefW16.progW16 (DefW16.cfgShieldU1 cnA cnM) ioIn ioOut) pubs
      ∧ progOKb (rowLog (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P)
          (DefW16.progW16 (DefW16.cfgShieldU1 cnA cnM) ioIn ioOut)
          (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.geom.slots = true := by
  obtain ⟨Ly, Pb, e⟩ := jPk_cov tag ioIn ioOut checkOpening Rp k
  have hlc : 0 < (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.logCols := by
    rw [jcInst_P, e]
    exact Nat.zero_lt_succ 13
  have hep : 0 < (jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k).P.endpointLogN := by
    rw [jcInst_P, e]
    exact Nat.zero_lt_succ 13
  refine ⟨Ly.cnA, Ly.cnM, ZK60.Exec.Block.Join.W16U1.Tab.pubsU1 Pb (ZK60.ProtocolClassify.shdP_bitLay Ly)
    (ZK60.ProtocolClassify.shdP_w16Pub Ly Pb) (ZK60.RunShape.Shield.shieldShape Ly).nG, ?_,
    DefW16.progW16_shieldU1_okP _ (by rw [jcInst_P]; exact jPk_slots tag ioIn ioOut checkOpening Rp k) hlc hep
      Ly.cnA Ly.cnM ioIn ioOut⟩
  rw [jcInst_P, e]
  rfl

/-- **`hdef` and `hprog` for a four-cut instance at block `k` of installed J** (`bi.jp = jInstJ … k`). -/
theorem jcInst_defProg4 {K : Type} [Field K] [Algebra GF K] {L : ℕ} {S : ZK60.Block.BlockShape}
    {Ct Cw Cg Cj Cd Cf : Type} {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf} (k : ℕ)
    (bi : BlkInst4 K L SrcC FP S Lay)
    (hjp : bi.jp = jInstJ tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k) :
    ∃ (cnA cnM : ℕ) (pubs : PubTabs),
      bi.jp.P.define = defineS (DefW16.progW16 (DefW16.cfgShieldU1 cnA cnM) ioIn ioOut) pubs
        ∧ progOKb (rowLog bi.jp.P) (DefW16.progW16 (DefW16.cfgShieldU1 cnA cnM) ioIn ioOut) bi.jp.P.geom.slots
          = true := by
  rw [hjp]
  exact jcInst_defProg tag ioIn ioOut checkOpening Rp srcEval tags kOpen nttLog first k

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- A pushed claim of a private table has the table's slices and the reserved pair as parts: three parts for a
one-slice table (the branch `ioSem` reads). -/
theorem jcBuildClaim_parts (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm value : Fp2) :
    (buildClaim P p point cd cm value).parts.length = p.slices.length + 2 := by
  simp [buildClaim]

/-- **Failure fixture**: `ioSem` reads a claim without parts as `0`, whatever J's matrix; so the IO agreement cannot be
asked at every claim (it is asked at the pushed ones). -/
theorem jcIoSem_short {K : Type} [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K)
    (s : ℕ) (v : Fp2) : ioSem U ev X s ⟨[], v⟩ = 0 := rfl

/-- The component's non-vacuity (gate convention). -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := (∀ (K : Type) [Field K] [Algebra GF K] (P : BlockParams) (cs : Cm → Block.ZClaim → K),
      JcClaimsAgree P cs cs)
    ∧ (∀ (P : BlockParams) (p : Priv) (point : List Fp2) (cd cm value : Fp2),
      (buildClaim P p point cd cm value).parts.length = p.slices.length + 2)
    ∧ (∀ (K : Type) [Field K] [Algebra GF K] (U : K) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : ℕ → K) (s : ℕ)
      (v : Fp2), ioSem U ev X s ⟨[], v⟩ = 0)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun _ _ _ P cs => jcClaimsAgree_refl P cs, jcBuildClaim_parts,
    fun _ _ _ U ev X s v => jcIoSem_short U ev X s v⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.PolyJ4

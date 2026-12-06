/-
The remaining input premises of the J8 readbacks, at the installed instance (SlotsCanon ruling: premises on the
honest prover's INPUTS, with a joint witness and the `Dim` facts instantiated by evaluation).

1. DATA, `TableOk`: every installed witness table is a `HonestShield.mkPcsTable` (columns `ofGF` images, one word
   per row) or the token table `shdP_epTable`; so `TableOk` holds at every installed table, for every witness and
   every draw (`mkPcsTable_ok`, `inOfWitness_ok`, `outOfWitness_ok`, `epTable_ok`, and for the admissible sample
   `fromAdmissible_tables`).
2. Public `Dim` facts, by evaluation: `incDims` / `outcDims` (the installed stage `Dim` is `shdP_stgDim` at
   `lt = 12`, the token's `shdP_epDim` at `epLogN = 8`; widths within `2^64`).
3. The slot data and the block `M` opener: `algorithms_slotCanon` (`SlotCanonLaw.DataCanon` of the installed
   IN-C, OUT-C and block slot data, at every sample and input) and `algorithms_blockMask` (the installed block `M`
   opener's canonical words, `OpenerLaws.maskFrom_laws`).
4. Joint witness (`RemainingIn`, `jointIn`): the remaining IN-C premises hold together at a small instance (one-row
   tables) with the installed `Dim`s, and `DataCanon` is inhabited (`zeroData_canon`); negative control
   `ragged_refused`.
-/
import ZK60Formal.Lib.SegmentRun.JHonest.BlockFrameProps
import ZK60Formal.Lib.SegmentRun.JHonest.ShieldSample

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace ZK60.Lib.SegmentRun.JHonest.InstalledPremises

open ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run
open ZK60.HonestOpen (Table)
open ZK60.HonestClassify (SlotData WProver slotN)
open ZK60.Circuit (GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JHonest.WriterShape (TableOk DimOf)
open ZK60.Lib.SegmentRun.JHonest.SlotCanonLaw (DataCanon WCanon)

/-! ## 1. DATA: the installed witness tables -/

theorem mkPcsTable_ok (logN lr q : ℕ) (h : logN ≤ 32) (rows : List (List Fp)) (salts : ℕ → Dig) :
    TableOk (ZK60.HonestShield.mkPcsTable logN lr q h rows salts) :=
  ⟨ZK60.HonestShield.mkPcsTable_cols_canon logN lr q h rows salts,
    ZK60.HonestShield.mkPcsTable_cols_length logN lr q h rows salts⟩

theorem inOfWitness_ok (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embeddingDigest : Dig)
    (tokens : shieldS0.Tok → ℕ) (rnd : ZK60.HonestShield.IncRand) :
    TableOk (NativeWiring.inOfWitness Rp embeddingDigest tokens rnd).a ∧
      ∀ ch, TableOk ((NativeWiring.inOfWitness Rp embeddingDigest tokens rnd).h ch) :=
  ⟨mkPcsTable_ok _ _ _ _ _ _, fun _ => mkPcsTable_ok _ _ _ _ _ _⟩

theorem outOfWitness_ok (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) {tokens : shieldS0.Tok → ℕ}
    (wit : ZK60.HonestShield.OutcWitness Rp tokens) (rnd : ZK60.HonestShield.OutcRand) :
    TableOk (NativeWiring.outOfWitness Rp wit rnd).a ∧ ∀ ch, TableOk ((NativeWiring.outOfWitness Rp wit rnd).h ch) :=
  ⟨mkPcsTable_ok _ _ _ _ _ _, fun _ => mkPcsTable_ok _ _ _ _ _ _⟩

theorem epTable_ok {Hdr : Type} (tag : MTag) (x : shieldS0.Tok → ℕ) (r : ZK60.ProtocolClassify.EpxSalt 6) :
    TableOk (ZK60.HonestShield.shdP_epTable (Hdr := Hdr) tag x r) :=
  ⟨ZK60.HonestShield.shdP_epTable_cols_canon tag x r, ZK60.HonestShield.shdP_epTable_cols_length tag x r⟩

/-- **The admissible sample's tables meet the DATA premises**, for every admissible input and every draw. -/
theorem fromAdmissible_tables (P : NativeWiring.ShieldInstance) (hR : ZK60.RunShape.ShieldU1.ShieldU1Run P.statement)
    (hWeights : ∀ b ∈ P.statement.blks, b.pub.Valid)
    (hIn : P.statement.inp.Valid) (hOut : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : ZK60.RunShape.classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) :
    let s := ShieldSample.fromAdmissible P hR hWeights hIn hOut tok hv d
    TableOk s.input.a ∧ (∀ ch, TableOk (s.input.h ch)) ∧ TableOk s.token ∧
      TableOk s.output.a ∧ ∀ ch, TableOk (s.output.h ch) := by
  intro s
  exact ⟨(inOfWitness_ok _ _ _ _).1, (inOfWitness_ok _ _ _ _).2, epTable_ok _ _ _, (outOfWitness_ok _ _ _).1,
    (outOfWitness_ok _ _ _).2⟩

/-! ## 2. Public `Dim` facts, by evaluation -/

theorem incDims (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (embDigest : Dig)
    (embFold : List Fp2 → List Fp2) (bInRow : ℕ) :
    DimOf (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).pub.lt
        (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).blk ∧
      DimOf (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).pub.epLogN
        (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).ed ∧
      (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).blk.encCols ≤ 2 ^ 64 ∧
      (ZK60.ProtocolClassify.shdP_incV tag Rp embDigest embFold bInRow).ed.encCols ≤ 2 ^ 64 :=
  ⟨⟨rfl, show 0 < 256 by decide⟩, ⟨rfl, show 0 < 256 by decide⟩, show 2 ^ 14 ≤ 2 ^ 64 by decide,
    show 2 ^ 11 ≤ 2 ^ 64 by decide⟩

theorem outcDims (tag : MTag) (Rp : ZK60.RunShape.ClassifyRunPublicP shieldS0) (wDigest : Dig) (bOutRow v : ℕ) :
    DimOf (ZK60.ProtocolClassify.shdP_outcV tag Rp wDigest bOutRow v).pub.lt
        (ZK60.ProtocolClassify.shdP_outcV tag Rp wDigest bOutRow v).blk ∧
      (ZK60.ProtocolClassify.shdP_outcV tag Rp wDigest bOutRow v).blk.encCols ≤ 2 ^ 64 :=
  ⟨⟨rfl, show 0 < 256 by decide⟩, show 2 ^ 14 ≤ 2 ^ 64 by decide⟩

/-! ## 3. The installed slot data and block `M` opener -/

section Algorithms

variable (C : NativeWiring.NativeConfig) {K : Type} [Field K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

theorem algorithms_slotCanon (s : NativeWiring.NativeSample) :
    (∀ ch ix x, DataCanon ((NativeWiring.algorithms C U hbij).inSlot s ch ix x)) ∧
      (∀ ix x, DataCanon ((NativeWiring.algorithms C U hbij).outSlot s ix x)) ∧
      ∀ k ix x, DataCanon ((NativeWiring.algorithms C U hbij).blockSlot s k ix x) :=
  ⟨fun _ _ _ => SlotCanonLaw.slotData_canon U hbij _ _ _ _ _ _,
    fun _ _ => SlotCanonLaw.slotData_canon U hbij _ _ _ _ _ _,
    fun _ _ _ => SlotCanonLaw.slotData_canon U hbij _ _ _ _ _ _⟩

theorem algorithms_blockMask (s : NativeWiring.NativeSample) (k : Fin blocks) :
    ∀ root fs t m, ((NativeWiring.algorithms C U hbij).blockOpen s k).mask root fs t = .ok m → MaskCanon m :=
  BlockFrameProps.maskFrom_canon C.H C.stageTag U hbij 23 (s.middle k).mask

end Algorithms

/-! ## 4. Joint witness and negative control -/

/-- The remaining IN-C input premises of `SlotCanonLaw.emitJIn_readbackN2`, at the projections they read. -/
structure RemainingIn (lt epLogN : ℕ) (blk ed : Block.Dim) (ta : Table) (th : List Fp2 → Table) (tok : Table) :
    Prop where
  hA : TableOk ta
  hH : ∀ ch, TableOk (th ch)
  hT : TableOk tok
  hBlk : DimOf lt blk
  hEd : DimOf epLogN ed
  hEncB : blk.encCols ≤ 2 ^ 64
  hEncE : ed.encCols ≤ 2 ^ 64

def jwTable : Table := ⟨[[Fp.new 3]], fun _ => [Fp.new 5], fun _ => ⟨List.replicate 32 0, by simp⟩⟩
def jwRagged : Table := ⟨[[Fp.new 3]], fun _ => [], fun _ => ⟨List.replicate 32 0, by simp⟩⟩

theorem jwTable_ok : TableOk jwTable :=
  ⟨fun _ x hx => by
    simp only [jwTable, List.mem_singleton] at hx
    subst hx
    exact Fp.new_canon 5, fun _ => rfl⟩

/-- **Joint witness**: the remaining IN-C premises hold together, at one-row tables and the INSTALLED `Dim`s and
logs (`incDims` shows the installed verifier's projections are exactly these). -/
theorem jointIn : RemainingIn 12 8 ZK60.ProtocolClassify.shdP_stgDim ZK60.ProtocolClassify.shdP_epDim jwTable
    (fun _ => jwTable) jwTable :=
  ⟨jwTable_ok, fun _ => jwTable_ok, jwTable_ok, ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, by decide, by decide⟩

/-- A slot strategy of zero words. -/
def zeroW : (n : ℕ) → WProver n
  | 0 => PUnit.unit
  | n + 1 => ([Fp2.zero], fun _ => zeroW n)

theorem zeroW_canon : ∀ n, WCanon n (zeroW n)
  | 0 => trivial
  | n + 1 => ⟨fun a ha => by
      simp only [zeroW, List.mem_singleton] at ha
      subst ha
      decide, fun _ _ => zeroW_canon n⟩

/-- A slot data of zero words (instantiates the structure hypothesis `DataCanon`). -/
def zeroData (P : BlockParams) : SlotData P :=
  ⟨fun _ _ _ _ _ => Fp2.zero, fun s _ _ _ _ => zeroW (slotN P s), fun _ _ _ _ _ _ => []⟩

theorem zeroData_canon (P : BlockParams) : DataCanon (zeroData P) :=
  ⟨fun _ _ _ _ _ => (show Fp2.zero.Canon by decide), fun _ _ _ _ _ => zeroW_canon _, fun _ _ _ _ _ _ x hx => by cases hx⟩

/-- Negative control: a column shorter than the table's rows refuses the DATA premise. -/
theorem ragged_refused : ¬ TableOk jwRagged := fun h => absurd (h.2 0) (by decide)

def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := RemainingIn 12 8 ZK60.ProtocolClassify.shdP_stgDim ZK60.ProtocolClassify.shdP_epDim jwTable
    (fun _ => jwTable) jwTable

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := ⟨(), trivial, jointIn⟩

end ZK60.Lib.SegmentRun.JHonest.InstalledPremises

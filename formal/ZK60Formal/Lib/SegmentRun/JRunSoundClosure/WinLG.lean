/-
Profile J v2 (D109), the reduction lane, the lc restatement (ruling J7b-2 (a)), part 1: **the window predicates and
the composition at an oracle family of later chains `LC`**.

The run bound's window layer reads the block verifier only through J6's block events (`evFirst`, …, `evIO`) and the
run-block bridge (`JcBrH`), all fixed to v1's later chain. With the tower-generic block verifier (`SBVer`: `BAccG`,
`JAccWG`, `ev*G` at `LC`; `SBBr`: `JcBrHG`, `jcEvBG`) every window predicate and composition lemma is restated here at
`LC`; the proofs are the originals' and read the acceptance only through `jAccWG_of`, `jblock_coverG`,
`jblock_cover_ioG` and `jAccW_ioG` (no tower semantics):

* `jAccW_ioG`: `JRunSound.jAccW_io` at any later chain (`jBlockVerifyG_ok`);
* `jwGoodG`, `jwGoodBG`, `jwGood4G`, **`jwGood5G`** (the windows of `RelInst`, `RelInstB`, `CBStW`, `CBBind`) with
  `jwGood_of_goodBG`, `jwGoodB_of_good4G`, `jwGood4_of_good5G`, `cb5_bind_coverG`, `cb5_first_coverG`,
  `bindJ_coverG`;
* `JcBrHAtG`, `jcNoEndAtG`, `jcCovBAtG`, `jcCovIAtG`, `jrelD_of_goodAtG`, **`jrelD_of_good5AtG`** (`FinJ4`'s
  composition at one oracle), `jcBrHAt_of_baseG`;
* v1 cross-checks: `jcBrHAt_eqG` (`rfl`) and `jwGood5_eqG` (`rfl` per window): at `LC := laterChain` the objects are
  the originals.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `SBVer`'s (the two leaf rules give different leaves, so `LC` matters;
the v1 instance of the generic tower is the existing verifier).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.FinJ4
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBBr
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinLG

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst (JWin JStW JBW JRelD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RelInstB (goodB_split)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4 JWin4 StRefIn StRefOut)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCvStL (stSplit_good)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JcCsIOD)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (JcCsIODAt jb4At jb4Base)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (bndOf bndOf_fin)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBBr (JcBrHG jcEvBG)
open scoped ENNReal

/-! ## 1. The acceptance's IO records at any later chain -/

section AccIO

variable {L : ℕ}

/-- **On J's acceptance, every IO claim of J6's W16R2 slot run is a terminal J recorded** into the block's census
records `ios` (the records `jBlockVerify` returns): the input claims with lane `input`, the output claims with lane
`output`. -/
theorem jAccW_ioG (LC : (HIn → Dig) → LaterCh) {SrcC FP : Type} (key : Option Dig) (domain : List UInt8) (J : JParams SrcC FP) (k hdrLen : ℕ)
    (G : QB L → Dig) (out : JOut) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (h : JAccWG LC key domain J k hdrLen G out bga rs acc) :
    ∃ ios t', jBlockVerifyG (liftH G) (LC (liftH G)) J k out.2 out.1.2
        (runOps (liftH G) (Tr.newKeyed (liftH G) domain key) out.1.1) = some (ios, t')
      ∧ (∀ c ∈ acc.claims.inp, RecBy J.P .input c ios) ∧ (∀ c ∈ acc.claims.out, RecBy J.P .output c ios) := by
  obtain ⟨⟨-, -, ios, t', hv⟩, hbga, t4w, -, -, -, hW, -, -, -⟩ := h
  refine ⟨ios, t', hv, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, recs, accJ, -, t4, -, -, hsl, -, -, -, -, -, -, -, hinp, hout⟩ :=
    jBlockVerifyG_ok (liftH G) (LC (liftH G)) J k out.2 out.1.2 _ ios t' hv
  unfold jBlockSlots at hsl
  dsimp only at hsl
  split at hsl
  · rename_i res hloop
    simp only [Except.ok.injEq, Prod.mk.injEq] at hsl
    obtain ⟨-, rfl⟩ := hsl
    obtain ⟨accW', hW', hio⟩ := jSlotsLoop_io (liftH G) J.P k _ _ _ out.2.slots [] 0 {} {} [] _ recs accJ ios t4
      hloop rfl ⟨fun c hc => by simp at hc, fun c hc => by simp at hc⟩
    subst hbga
    rw [hW] at hW'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hW'
    obtain ⟨-, rfl, -⟩ := hW'
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases hio.1 c hc with h1 | h1
      · rw [hinp] at h1; cases h1
      · exact h1
    · rcases hio.2 c hc with h1 | h1
      · rw [hout] at h1; cases h1
      · exact h1
  · cases hsl

end AccIO

/-! ## 2. The window predicates at the later chains `LC` -/

section Comp

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (LC : (HIn → Dig) → LaterCh) (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (fams : List (ℕ × ℕ)) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
  (fH : (HIn → Dig) → SrcC → FirstBlock FP) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)
  (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)

/-- **Window `w` is good at `G`**: the census, IN-C and OUT-C hold on an accepted run (the stages with a true census);
block `k`'s window is the negation of J6's event of that kind at the oracle-indexed first rung (the IO window on an
accepted run). -/
def jwGoodG : JWin → (QB L → Dig) → Prop
  | .inl .census, G => RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G
  | .inl .inS, G => RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G → InSat G
  | .inl .outS, G => RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G → OutSat G
  | .inr (k, .first), G => ¬ evFirstG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .later), G => ¬ evLaterG LC key domain k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .m), G => ¬ evMG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .sc), G => ¬ evScG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .rel), G => ¬ evRelG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .lk), G => ¬ evLkG LC U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .io), G => RunAcc E R B I BT JT l segs G →
      ¬ evIOG LC U key domain hs hL π ix k.1 (jcAtH (bi k.1) fH G) (X G) G

/-- **Window `w` is good at `G`, option (b)**: as `RelInst.jwGood`, except block `k`'s relation window also excludes
the helper event `hlp k` and its lookup window only the lookup event without it. -/
def jwGoodBG : JWin → (QB L → Dig) → Prop
  | .inl c, G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix (.inl c) G
  | .inr (k, .first), G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .first)) G
  | .inr (k, .later), G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .later)) G
  | .inr (k, .m), G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .m)) G
  | .inr (k, .sc), G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .sc)) G
  | .inr (k, .rel), G => ¬ evRelG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G
  | .inr (k, .lk), G => ¬ (evLkG LC U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ hlp k.1 G)
  | .inr (k, .io), G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inr (k, .io)) G

/-- **Every narrowed window good gives every original window good**, for any helper event. -/
theorem jwGood_of_goodBG (G : QB L → Dig)
    (hg : ∀ w, jwGoodBG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp w G) :
    ∀ w, jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix w G := by
  rintro (c | ⟨k, w⟩)
  · exact hg (.inl c)
  · cases w with
    | first => exact hg (.inr (k, .first))
    | later => exact hg (.inr (k, .later))
    | m => exact hg (.inr (k, .m))
    | sc => exact hg (.inr (k, .sc))
    | rel => exact (goodB_split (hg (.inr (k, .rel))) (hg (.inr (k, .lk)))).1
    | lk => exact (goodB_split (hg (.inr (k, .rel))) (hg (.inr (k, .lk)))).2
    | io => exact hg (.inr (k, .io))

/-- **Window `w` of the 187 is good at `G`**: the census as `RelInst.jwGood`; each stage's LogUp window excludes the
refused relation WITH its LogUp event, its slots + define union window the refused relation WITHOUT it; block windows
as `RelInstB.jwGoodB hlp`. -/
def jwGood4G : JWin4 → (QB L → Dig) → Prop
  | .inl .census, G => jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix
      (.inl .census) G
  | .inl .inLk, G => ¬ (StRefIn U E R B I BT JT l segs ev X InSat G ∧ lkIn G)
  | .inl .inSd, G => ¬ (StRefIn U E R B I BT JT l segs ev X InSat G ∧ ¬ lkIn G)
  | .inl .outLk, G => ¬ (StRefOut U E R B I BT JT l segs ev X OutSat G ∧ lkOut G)
  | .inl .outSd, G => ¬ (StRefOut U E R B I BT JT l segs ev X OutSat G ∧ ¬ lkOut G)
  | .inr kw, G => jwGoodBG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp (.inr kw) G

/-- **Every window of the 187 good gives every window of `RelInstB`'s 185 good**, for any `lkIn`, `lkOut`, `hlp`: the
two windows of a stage give the stage's original good predicate (`WinCvStL.stSplit_good`). -/
theorem jwGoodB_of_good4G (G : QB L → Dig)
    (hg : ∀ w, jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut w G) :
    ∀ w : JWin, jwGoodBG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp w G := by
  rintro (c | kw)
  · cases c with
    | census => exact hg (.inl .census)
    | inS =>
      intro hacc hc
      by_contra hn
      exact stSplit_good (hg (.inl .inSd)) (hg (.inl .inLk)) ⟨hacc, hc, hn⟩
    | outS =>
      intro hacc hc
      by_contra hn
      exact stSplit_good (hg (.inl .outSd)) (hg (.inl .outLk)) ⟨hacc, hc, hn⟩
  · exact hg (.inr kw)

/-- **Window `w` of the 213 is good at `G`**: block `k`'s first-rung window excludes the first-rung failure WITHOUT
`bnd k`, its bind window the first-rung failure WITH it; every other window as `CBStW.jwGood4`. -/
def jwGood5G : JWin5 → (QB L → Dig) → Prop
  | .inl s, G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      (.inl s) G
  | .inr (k, .first), G => ¬ (¬ jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp
      lkIn lkOut (.inr (k, .first)) G ∧ ¬ bnd k.1 G)
  | .inr (k, .bind), G => ¬ (¬ jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp
      lkIn lkOut (.inr (k, .first)) G ∧ bnd k.1 G)
  | .inr (k, .later), G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .later)) G
  | .inr (k, .m), G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .m)) G
  | .inr (k, .sc), G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .sc)) G
  | .inr (k, .rel), G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .rel)) G
  | .inr (k, .lk), G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .lk)) G
  | .inr (k, .io), G => jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn
      lkOut (.inr (k, .io)) G

/-- **Every window of the 213 good gives every window of the 187 good**, for any `bnd` (`WinCvStL.stSplit_good` on
the first rung's two windows). -/
theorem jwGood4_of_good5G (G : QB L → Dig)
    (hg : ∀ w, jwGood5G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      w G) :
    ∀ w : JWin4, jwGood4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut w G
  := by
  rintro (s | ⟨k, w⟩)
  · exact hg (.inl s)
  · cases w with
    | first => exact not_not.mp (stSplit_good (hg (.inr (k, .first))) (hg (.inr (k, .bind))))
    | later => exact hg (.inr (k, .later))
    | m => exact hg (.inr (k, .m))
    | sc => exact hg (.inr (k, .sc))
    | rel => exact hg (.inr (k, .rel))
    | lk => exact hg (.inr (k, .lk))
    | io => exact hg (.inr (k, .io))

/-- **The bind window's cover shape**: block `k`'s bind window not good gives the first-rung event and `bnd k`. -/
theorem cb5_bind_coverG (G : QB L → Dig) (k : Fin blocks)
    (h : ¬ jwGood5G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      (.inr (k, .bind)) G) :
    evFirstG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ bnd k.1 G :=
  let h' := not_not.mp h; ⟨not_not.mp h'.1, h'.2⟩

/-- **The first-rung window's cover shape**: block `k`'s first-rung window not good gives the first-rung event
without `bnd k`. -/
theorem cb5_first_coverG (G : QB L → Dig) (k : Fin blocks)
    (h : ¬ jwGood5G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      (.inr (k, .first)) G) :
    evFirstG LC U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G ∧ ¬ bnd k.1 G :=
  let h' := not_not.mp h; ⟨not_not.mp h'.1, h'.2⟩

/-- **THE BIND WINDOW'S COVER** (closure B's `hacc` at `.inr (k, .bind)`, with `bnd := bndOf Ev`): a bind window that
is not good is in its own event. -/
theorem bindJ_coverG (Ev Xw : JWin5 → (QB L → Dig) → Prop) (G : QB L → Dig) (k : Fin blocks)
    (h : ¬ jwGood5G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut
      (bndOf Ev) (.inr (k, .bind)) G) :
    Ev (.inr (k, .bind)) G ∨ Xw (.inr (k, .bind)) G :=
  Or.inl ((bndOf_fin Ev k G).mp (cb5_bind_coverG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat
    π ix hlp lkIn lkOut (bndOf Ev) G k h).2)

end Comp

/-! ## 3. The composition at one oracle at the later chains `LC` -/

section At

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (LC : (HIn → Dig) → LaterCh) (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- **The run–block bridge at one oracle** (`BridgeH.Run.JcBrH` is this at every oracle). -/
def JcBrHAtG (G : QB L → Dig) : Prop :=
  ∀ (T : ZK60.J.RunTrace (E G) (R G) (B G) (I G) (BT G) (JT G) l (segs G)) k (hk : k < blocks),
    BAccG LC key domain k (jcAtH (bi k) fH G) G ∧ ∀ ios t', jBlockVerifyG (liftH G) (LC (liftH G)) (jcAtH (bi k) fH G).jp k
      ((bi k).A.run G).2 ((bi k).A.run G).1.2 (runOps (liftH G) (Tr.newKeyed (liftH G) domain key)
        ((bi k).A.run G).1.1) = some (ios, t') → ios = (T.blk k hk).recs

include hU in
/-- `BridgeH.Run.jcNoEndH` at one oracle. -/
theorem jcNoEndAtG (G : QB L → Dig) (hBr : JcBrHAtG LC key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G)
    (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G) (k : ℕ) (hk : k < blocks) :
    ¬ evEndG LC U key domain hs hL k (jcAtH (bi k) fH G) G := by
  intro h1
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨-, hios⟩ := hBr T k hk
  obtain ⟨bga, rs, acc, hw, hnio⟩ := h1
  obtain ⟨ios, t', hv, hin, hout⟩ := jAccW_ioG LC key domain (jcAtH (bi k) fH G).jp k (bi k).hdrLen G _ bga rs acc hw
  have hrecs := hios ios t' hv
  obtain ⟨-, -, -, -, hblk⟩ := T.census_spec
  obtain ⟨ti, tO, hrk, hmi, hmo⟩ := hblk k hk
  have hcs := hcsIO hacc k hk
  exact hnio (ioTrue_of_recs U hU ev (X G) (bi k).jp.P k _ (fun c => (hcs c).1) (fun c => (hcs c).2) ti tO
    (hc T _ hmi) (hc T _ hmo) acc ios (hrecs.trans hrk) hin hout)

include hU in
/-- `BridgeH.Run.jcCovB` at one oracle. -/
theorem jcCovBAtG (G : QB L → Dig) (hBr : JcBrHAtG LC key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G) (fams : List (ℕ × ℕ))
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G) (k : ℕ) (hk : k < blocks)
    (hns : ¬ BSat key domain hs hL (bi k) G) : jcEvBG LC U key domain hs hL bi fH fams k G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨hba, -⟩ := hBr T k hk
  rcases jblock_coverG LC U key domain hs hL fams hF (hW k) (h24 k) k (jcAtH (bi k) fH G) G hba hns with
    h1 | h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact absurd h1 (jcNoEndAtG LC U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO hacc hc k hk)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))

include hU in
/-- `BridgeH.Run.jcCovI` at one oracle. -/
theorem jcCovIAtG (G : QB L → Dig) (hBr : JcBrHAtG LC key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G) (fams : List (ℕ × ℕ)) (π : K → GF)
    (ix : Ct × Cw → ℕ) (hacc : RunAcc E R B I BT JT l segs G) (hc : CensusOK E R B I BT JT l segs U ev X G)
    (k : ℕ) (hk : k < blocks) (hnb : ¬ BIO key domain hs hL π ix k (bi k) (X G) G) :
    jcEvBG LC U key domain hs hL bi fH fams k G ∨ evIOG LC U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G := by
  obtain ⟨T⟩ := ZK60.J.accept_trace _ _ _ _ _ _ _ _ hacc
  obtain ⟨hba, -⟩ := hBr T k hk
  rcases jblock_cover_ioG LC U key domain hs hL π ix k (jcAtH (bi k) fH G) (X G) G hba hnb with
    h1 | h1 | h1 | h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr (Or.inl h1))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h1)))
  · exact absurd h1 (jcNoEndAtG LC U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO hacc hc k hk)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h1))))
  · exact Or.inr h1

include hU in
/-- **THE COMPOSITION AT ONE ORACLE** (`RelInst.jrelD_of_good` with the bridge and the IO claims at `G` only). -/
theorem jrelD_of_goodAtG (fams : List (ℕ × ℕ)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (G : QB L → Dig) (hBr : JcBrHAtG LC key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGoodG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G := by
  have hc : CensusOK E R B I BT JT l segs U ev X G := hg (.inl .census) hacc
  refine ⟨hc, hg (.inl .inS) hacc hc, hg (.inl .outS) hacc hc, fun k hk => ?_, fun k hk => ?_⟩
  · by_contra hns
    rcases jcCovBAtG LC U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO fams hF hW h24 hacc hc k hk hns
      with h | h | h | h | h | h
    · exact (hg (.inr (⟨k, hk⟩, .first))) h
    · exact (hg (.inr (⟨k, hk⟩, .later))) h
    · exact (hg (.inr (⟨k, hk⟩, .m))) h
    · exact (hg (.inr (⟨k, hk⟩, .sc))) h
    · exact (hg (.inr (⟨k, hk⟩, .rel))) h
    · exact (hg (.inr (⟨k, hk⟩, .lk))) h
  · by_contra hnb
    rcases jcCovIAtG LC U hU key domain hs hL E R B I BT JT l segs ev X bi fH G hBr hcsIO fams π ix hacc hc k hk hnb
      with (h | h | h | h | h | h) | h
    · exact (hg (.inr (⟨k, hk⟩, .first))) h
    · exact (hg (.inr (⟨k, hk⟩, .later))) h
    · exact (hg (.inr (⟨k, hk⟩, .m))) h
    · exact (hg (.inr (⟨k, hk⟩, .sc))) h
    · exact (hg (.inr (⟨k, hk⟩, .rel))) h
    · exact (hg (.inr (⟨k, hk⟩, .lk))) h
    · exact (hg (.inr (⟨k, hk⟩, .io))) hacc h

include hU in
/-- **The 213 windows' composition at one oracle** (`CBBind.jrelD_of_good5` with the bridge and the IO claims at `G`
only). -/
theorem jrelD_of_good5AtG (fams : List (ℕ × ℕ)) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF)
    (ix : Ct × Cw → ℕ) (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop)
    (bnd : ℕ → (QB L → Dig) → Prop) (G : QB L → Dig) (hBr : JcBrHAtG LC key domain E R B I BT JT l segs bi fH G)
    (hcsIO : JcCsIODAt U key domain hs hL E R B I BT JT l segs ev X bi G)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGood5G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
      w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G :=
  jrelD_of_goodAtG LC U hU key domain hs hL E R B I BT JT l segs ev X bi fH fams InSat OutSat π ix G hBr hcsIO hF hW h24
    hacc (jwGood_of_goodBG LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp G
      (jwGoodB_of_good4G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut G
        (jwGood4_of_good5G LC U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd
          G hg)))

end At

/-! ## 4. The four-cut family -/

section Fam

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (LC : (HIn → Dig) → LaterCh) (U : K) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)

/-- **The bridge at the base gives the bridge at the family read at every oracle** (the bridge reads `jp`, `hdrLen`,
`A` only: definitional). -/
theorem jcBrHAt_of_baseG (hBr : JcBrHG LC key domain E R B I BT JT l segs (jb4Base b4) fH) (G : QB L → Dig) :
    JcBrHAtG LC key domain E R B I BT JT l segs (jb4At key domain hs hL b4 G) fH G :=
  fun T k hk => hBr G T k hk

end Fam

/-! ## 5. The v1 instance -/

section V1

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (U : K) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (fams : List (ℕ × ℕ)) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
  (fH : (HIn → Dig) → SrcC → FirstBlock FP) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)
  (hlp : ℕ → (QB L → Dig) → Prop) (lkIn lkOut : (QB L → Dig) → Prop) (bnd : ℕ → (QB L → Dig) → Prop)

/-- **At `LC := laterChain` the bridge at one oracle is `FinJ4.JcBrHAt`.** -/
theorem jcBrHAt_eqG (G : QB L → Dig) :
    FinJ4.JcBrHAt key domain E R B I BT JT l segs bi fH G
      = JcBrHAtG ZK60.B6b.TowerExec.laterChain key domain E R B I BT JT l segs bi fH G := rfl

/-- **At `LC := laterChain` every window predicate is `CBBind.jwGood5`'s** (`rfl` per window). -/
theorem jwGood5_eqG (w : JWin5) (G : QB L → Dig) :
    CBBind.jwGood5 U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix hlp lkIn lkOut bnd w G
      = jwGood5G ZK60.B6b.TowerExec.laterChain U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat
        π ix hlp lkIn lkOut bnd w G := by
  rcases w with s | ⟨k, j⟩
  · cases s <;> rfl
  · cases j <;> rfl

end V1

/-! ## 6. Non-vacuity -/

/-- The component's non-vacuity is `SBVer`'s: the two leaf rules give different leaves (so `LC` matters), and the v1
instance of the generic tower is the existing verifier. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := SBVer.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := SBVer.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinLG

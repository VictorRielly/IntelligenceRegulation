/-
D102 step 7, lane J7 closure, session 20, item 2 (ruling-independent; Neon 2026-12-05T07:33:00Z ruling (b)): **the
value-side composition: every window good implies J's relation**, and J's run soundness at the INSTALLED receipt
verifier with the event "J's relation fails".

`AsmInst.jrun_sound_inst` bounds `Pr[verifyReceipt accepts ∧ ¬ ∀ w, GoodW w]` for any finite window family. This file
fixes J's window family and its good predicates from J6's per-block events, and composes them into J's relation (the
relation `BridgeH.Run.jrun_knowledge_H` concludes; the value-side counterpart of the old `KnowJF` composition):

* `JStW` (the run-level windows: the census, IN-C, OUT-C), `JBW` (block `k`'s seven windows: first rung, later rungs,
  `M`, `Sc`, `Rel`, `Lk`, IO), `JWin := JStW ⊕ (Fin blocks × JBW)` (finite: `jwin_card`, `3 + 26 · 7 = 185`);
* `jwGood`: a window's good predicate: the census (accepted ⇒ `CensusOK`), IN-C/OUT-C (accepted with a true census ⇒
  `InSat`/`OutSat`), and for block `k` the NEGATION of J6's event read at the oracle-indexed first rung (`evFirst`,
  `evLater`, `evM`, `evSc`, `evRel`, `evLk` at `jcAtH (bi k) fH G`; the IO window: accepted ⇒ `¬ evIO`);
* `JRelD`: J's relation (`CensusOK ∧ InSat ∧ OutSat ∧ ∀ k < blocks, BSat ∧ JChainD`);
* **`jrelD_of_good`**: on an accepted run, every window good gives `JRelD`, from the EXISTING pointwise covers
  `BridgeH.Run.jcCovB` / `jcCovI` (premises `hBr`, `hcsIO`, `hF`, `hW`, `h24`, exactly `jrun_knowledge_H`'s);
* `prH_rel_le` (generic): a composition `Acc → (∀ w, GoodW w) → Rel` moves the bound from `¬ ∀ w, GoodW w` to `¬ Rel`;
* the installed records as functions of the oracle (`iE`, `iR`, `iB`, `iI`, `iBT`, `iJT`; `runAcc_inst_iff`: `RunAcc`
  at them IS `AsmInst.InstAcc`, `Iff.rfl`);
* **`jrun_rel_inst`**: `Pr[verifyReceipt accepts ∧ ¬ JRelD]` at J's installed verifier is at most `jrun_sound_inst`'s
  bound `qa·εmax + (bV·εmax + B) + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig`, with the window
  family `JWin`, its good predicates `jwGood`, and the per-window covers `hacc` (acceptance at the adapted record and
  window `w` not good give the window event) the named inputs.

Named premises (none carries the conclusion): `jrun_sound_inst`'s (window cores, covers, verifier components) and
`jrun_knowledge_H`'s deterministic bridge `hBr`, extraction stability `hcsIO`, the families' facts `hF`, `hW`, `h24`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `prH_rel_le` with `AsmInst.fxSound` at `RunFS.tf`'s two overlapping
windows, `Rel H := ¬ fxEv false H ∧ ¬ fxEv true H` (`fxRel`: the bound moved to the relation's failure); its event has a
member at `RunFS.tfH` (`fxRel_member`: window `true` fires) and the evaluated bound is `19/64 < 1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.AsmInst
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Circuit (gP GF)
open ZK60.ProtocolClassify (prH_mono)
open ZK60.B6b.TowerExec (BlockSrc SiteJ FirstBlock)
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JHonest.WireVerify (Layout PublicInstance verifyReceipt)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinRun (wvW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunPub (runStepsPub stageStepsPub wireBlockTowerPub wireJointTowerPub)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SigAd (SigJ adaptE adaptR adaptI adaptJT jDecInI gIn)
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP InstAcc jrun_sound_inst fxEv fxSound fx_member
  fx_bound_lt_one)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH JChainD JcBrH JcCsIOD jcCovB jcCovI)
open scoped ENNReal

/-! ## 1. J's window family -/

/-- **The run-level windows**: the census (J's opening), IN-C, OUT-C. -/
inductive JStW
  | census
  | inS
  | outS
  deriving DecidableEq

instance : Fintype JStW := Fintype.ofList [.census, .inS, .outS] (fun w => by cases w <;> decide)

/-- **Block `k`'s windows**: the first rung, the later rungs, `M`, the slots' sum-checks, the relations, the lookups,
the IO slots. -/
inductive JBW
  | first
  | later
  | m
  | sc
  | rel
  | lk
  | io
  deriving DecidableEq

instance : Fintype JBW := Fintype.ofList [.first, .later, .m, .sc, .rel, .lk, .io] (fun w => by cases w <;> decide)

/-- **J's windows**: the run-level ones and seven per block. -/
abbrev JWin := JStW ⊕ (Fin blocks × JBW)

/-- `3 + 26 · 7 = 185` windows. -/
theorem jwin_card : Fintype.card JWin = 185 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rfl

/-! ## 2. The good predicates and the composition -/

section Comp

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
variable {Sg : Sig} (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
  (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg) (B : (QB L → Dig) → BlockSteps Sg)
  (I : (QB L → Dig) → StageSteps Sg)
  (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
  (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof) (l : ℕ)
  (segs : (QB L → Dig) → List Sg.Bytes) (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K)
  (fams : List (ℕ × ℕ)) (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k))
  (fH : (HIn → Dig) → SrcC → FirstBlock FP) (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)

/-- **Window `w` is good at `G`**: the census, IN-C and OUT-C hold on an accepted run (the stages with a true census);
block `k`'s window is the negation of J6's event of that kind at the oracle-indexed first rung (the IO window on an
accepted run). -/
def jwGood : JWin → (QB L → Dig) → Prop
  | .inl .census, G => RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G
  | .inl .inS, G => RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G → InSat G
  | .inl .outS, G => RunAcc E R B I BT JT l segs G → CensusOK E R B I BT JT l segs U ev X G → OutSat G
  | .inr (k, .first), G => ¬ evFirst U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .later), G => ¬ evLater key domain k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .m), G => ¬ evM U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .sc), G => ¬ evSc U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .rel), G => ¬ evRel U key domain hs hL k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .lk), G => ¬ evLk U key domain hs hL fams k.1 (jcAtH (bi k.1) fH G) G
  | .inr (k, .io), G => RunAcc E R B I BT JT l segs G →
      ¬ evIO U key domain hs hL π ix k.1 (jcAtH (bi k.1) fH G) (X G) G

/-- **J's relation** at `G` (`jrun_knowledge_H`'s): the census true of J's extracted matrix, the two stages, every
block's `BlockSat`, and the blocks' planes chained to J's. -/
def JRelD (G : QB L → Dig) : Prop :=
  CensusOK E R B I BT JT l segs U ev X G ∧ InSat G ∧ OutSat G
    ∧ (∀ k < blocks, BSat key domain hs hL (bi k) G) ∧ JChainD key domain hs hL π ix bi X G

include hU in
/-- **THE COMPOSITION**: on an accepted run, every window good gives J's relation (`jcCovB`, `jcCovI`). -/
theorem jrelD_of_good (hBr : JcBrH key domain E R B I BT JT l segs bi fH)
    (hcsIO : JcCsIOD U key domain hs hL E R B I BT JT l segs ev X bi)
    (hF : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (G : QB L → Dig) (hacc : RunAcc E R B I BT JT l segs G)
    (hg : ∀ w, jwGood U key domain hs hL E R B I BT JT l segs ev X fams bi fH InSat OutSat π ix w G) :
    JRelD U key domain hs hL E R B I BT JT l segs ev X bi InSat OutSat π ix G := by
  have hc : CensusOK E R B I BT JT l segs U ev X G := hg (.inl .census) hacc
  refine ⟨hc, hg (.inl .inS) hacc hc, hg (.inl .outS) hacc hc, fun k hk => ?_, fun k hk => ?_⟩
  · by_contra hns
    rcases jcCovB U hU key domain hs hL E R B I BT JT l segs ev X bi fH hBr hcsIO fams hF hW h24 G hacc hc k hk hns
      with h | h | h | h | h | h
    · exact (hg (.inr (⟨k, hk⟩, .first))) h
    · exact (hg (.inr (⟨k, hk⟩, .later))) h
    · exact (hg (.inr (⟨k, hk⟩, .m))) h
    · exact (hg (.inr (⟨k, hk⟩, .sc))) h
    · exact (hg (.inr (⟨k, hk⟩, .rel))) h
    · exact (hg (.inr (⟨k, hk⟩, .lk))) h
  · by_contra hnb
    rcases jcCovI U hU key domain hs hL E R B I BT JT l segs ev X bi fH hBr hcsIO fams π ix G hacc hc k hk hnb
      with (h | h | h | h | h | h) | h
    · exact (hg (.inr (⟨k, hk⟩, .first))) h
    · exact (hg (.inr (⟨k, hk⟩, .later))) h
    · exact (hg (.inr (⟨k, hk⟩, .m))) h
    · exact (hg (.inr (⟨k, hk⟩, .sc))) h
    · exact (hg (.inr (⟨k, hk⟩, .rel))) h
    · exact (hg (.inr (⟨k, hk⟩, .lk))) h
    · exact (hg (.inr (⟨k, hk⟩, .io))) hacc h

end Comp

/-! ## 3. Moving the bound to the relation's failure -/

section Move

variable {W Q D : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Nonempty D]

/-- **The relation's failure is a window's failure** (generic): with a composition `Acc → (∀ w, GoodW w) → Rel`,
`Pr[Acc ∧ ¬ Rel] ≤ Pr[Acc ∧ ¬ ∀ w, GoodW w]`. -/
theorem prH_rel_le (Acc Rel : (Q → D) → Prop) (GoodW : W → (Q → D) → Prop)
    (hcomp : ∀ H, Acc H → (∀ w, GoodW w H) → Rel H) :
    prH (fun H => Acc H ∧ ¬ Rel H) ≤ prH (fun H => Acc H ∧ ¬ ∀ w, GoodW w H) :=
  prH_mono (fun H hH => ⟨hH.1, fun hg => hH.2 (hcomp H hH.1 hg)⟩)

end Move

/-! ## 4. At J's installed receipt verifier -/

section Inst

variable {PB : Type} {Vi : IncV} {p : ZK60.ProtocolClassify.RtPart} {L : ℕ}

/-- The installed entry, retyped (oracle-free). -/
def iE (V : PublicInstance PB) : (QB L → Dig) → Entry (SigJ PB Vi p) := fun _ => adaptE V.entry

/-- The installed run record at the oracle, retyped with the shaped IN-C decoder. -/
def iR (V : PublicInstance PB) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p) :
    (QB L → Dig) → RunSteps (SigJ PB Vi p) :=
  fun G => adaptR (runStepsPub (liftH G) V) (jDecInI (liftH G) V Ic)

/-- The installed block record at the oracle. -/
def iB (V : PublicInstance PB) : (QB L → Dig) → BlockSteps (SigJ PB Vi p) :=
  fun G => jBlockSteps (Bytes := List UInt8) (InSeg := JInSeg Vi p) (OutSeg := StageSeg) (Blk := PB)
    (WideClaims := List SiteJ) (JointProof := List UInt8) (liftH G) V.blocksAt

/-- The installed stage record at the oracle, retyped. -/
def iI (V : PublicInstance PB) : (QB L → Dig) → StageSteps (SigJ PB Vi p) :=
  fun G => adaptI (stageStepsPub (liftH G) V)

/-- The installed block tower at the oracle. -/
def iBT (V : PublicInstance PB) :
    (QB L → Dig) → ZK60.B6b.BlockTowerIface (SigJ PB Vi p).TS (SigJ PB Vi p).CS (SigJ PB Vi p).Dig
      (SigJ PB Vi p).SrcClaims (SigJ PB Vi p).TowerProof :=
  fun G => wireBlockTowerPub (liftH G) V

/-- The installed joint tower at the oracle, on bytes. -/
def iJT (V : PublicInstance PB) :
    (QB L → Dig) → ZK60.B6b.TowerIface (SigJ PB Vi p).TS (SigJ PB Vi p).CS (SigJ PB Vi p).Dig
      (SigJ PB Vi p).WideClaims (SigJ PB Vi p).JointProof :=
  fun G => adaptJT OutWire.shield3bOutJointGeo (wireJointTowerPub (liftH G) V)

/-- **`RunAcc` at the installed records IS the adapted record's acceptance** (`AsmInst.InstAcc`). -/
theorem runAcc_inst_iff (V : PublicInstance PB)
    (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    (Adv : OC (QB L) Dig (List (List UInt8))) (G : QB L → Dig) :
    RunAcc (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) G
      ↔ InstAcc V Ic (Adv.run G) G :=
  Iff.rfl

variable {K : Type} [Field K] [Algebra GF K]
variable {Ct Cw Cg Cj Cd Cf : Type} [Fintype Ct] [Fintype Cw] [Fintype Cg] [Fintype Cj]
  [Fintype Cd] [Fintype Cf] [DecidableEq Ct] [DecidableEq Cw] [DecidableEq Cg] [DecidableEq Cj] [DecidableEq Cd]
  [DecidableEq Cf]
variable {SrcC FP : Type} {S : ℕ → ZK60.Block.BlockShape}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}

/-- **J's RUN SOUNDNESS AT THE INSTALLED RECEIPT VERIFIER, EVENT "J's RELATION FAILS"**: the probability that
`WireVerify.verifyReceipt` accepts the run adversary's frames while J's relation `JRelD` fails is at most
`qa·εmax + (bV·εmax + B) + collBound (qa + bV + nV) Dig + collBound (qa + bV + nV + 1) Dig` (`jrun_sound_inst`'s),
over J's window family `JWin` with the good predicates `jwGood` (composition `jrelD_of_good`). -/
theorem jrun_rel_inst (U : K) (hU : U ^ 2 = algebraMap GF K 7) (key : Option Dig) (domain : List UInt8)
    (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (V : PublicInstance PB) (Ic : ZK60.ProtocolClassify.RtInc L (fun _ : Unit => Vi) (fun _ => gIn V) p)
    -- the run-level Fiat–Shamir data (`jrun_sound_inst`)
    {ι It α : Type} (C : ChainEncF ι It (QB L) Dig) (Stp : Steps It) (Wd : Wins JWin ι It (QB L) Dig α)
    (εmax : ℝ≥0∞) (hF : ∀ c τ it, eF Wd c τ it ≤ εmax)
    (hround : ∀ w P τ it, Wd.inW w (τ.map Prod.fst) → (∃ hs : List It, τ.map Prod.fst = hs.flatMap Stp.items) →
      ¬ Wd.St w P τ →
      (PMF.uniformOfFintype (Fin (Stp.wd it) → Dig)).toOuterMeasure
        {b | Wd.St w P (τ ++ Stp.ents it (List.ofFn b))} ≤ Wd.e w τ it)
    (hstab : ∀ w (H : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (It × Dig)) (qs : List (QB L)),
      (C.toEnc (Wd.root w)).Chain H τ qs → Wd.inW w (τ.map Prod.fst) → (∀ y ∈ qs, y ∈ P.map Prod.fst) →
        P <+: P' → (∀ e ∈ P', e.2 = H e.1) →
        (Wd.St w P τ ↔ Wd.St w P' τ) ∧ ∀ (it : It) (ds : List Dig),
          (Wd.St w P (τ ++ Stp.ents it ds) ↔ Wd.St w P' (τ ++ Stp.ents it ds)))
    (hcov : ∀ w o pre it post, Wd.heads w o = pre ++ it :: post → Wd.s w ≤ pre.length →
      Wd.inW w (pre.flatMap Stp.items))
    (chs : α → List (ι × List It))
    (hwin : ∀ w o, ∃ hd, (Wd.root w, hd) ∈ chs o ∧ Wd.heads w o <+: hd)
    (ℓ : ℕ) (hℓ : ∀ o, ∀ q ∈ chs o, (q.2.flatMap Stp.items).length ≤ ℓ)
    (nV : ℕ) (hnV : ∀ o, fLen Stp (chs o) ≤ nV)
    (Bv : ℝ≥0∞) (hB : ∀ (H : QB L → Dig) (o : α), vTotF C Stp Wd H [] (chs o) ≤ Bv)
    (Adv : OC (QB L) Dig (List (List UInt8))) (qa : ℕ) (hA : Adv.Bounded qa)
    (vOC : List (List UInt8) → OC (QB L) Dig α) (bV : ℕ) (hv : ∀ b, (vOC b).Bounded bV)
    -- J's relation and its windows (`jrun_knowledge_H`'s data)
    (ev : (ℕ → K) → ℕ → ℕ → List K → K) (X : (QB L → Dig) → ℕ → K) (fams : List (ℕ × ℕ))
    (hFm : ZK60.Circuit.FamsOK fams) (hW : ∀ k, ZK60.Layout.W16Widths (S k) fams) (h24 : ∀ k, (S k).h24 = true)
    (bi : (k : ℕ) → BlkInst K L SrcC FP (S k) (Lay k)) (fH : (HIn → Dig) → SrcC → FirstBlock FP)
    (InSat OutSat : (QB L → Dig) → Prop) (π : K → GF) (ix : Ct × Cw → ℕ)
    (hBr : JcBrH key domain (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) bi fH)
    (hcsIO : JcCsIOD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
      (fun G => Adv.run G) ev X bi)
    -- the window events and the per-window covers
    (Ev : JWin → (QB L → Dig) → Prop)
    (hEv : ∀ w G, Ev w G →
      ¬ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G []
            (((Wd.heads w ((runP Adv vOC).run G)).take (Wd.s w)).flatMap Stp.items))
        ∧ Wd.St w ((runF C Stp (runP Adv vOC) chs).runLog G).2
          ((C.toEnc (Wd.root w)).chainFrom G [] ((Wd.heads w ((runP Adv vOC).run G)).flatMap Stp.items)))
    (hacc : ∀ w G, InstAcc V Ic (Adv.run G) G →
      ¬ jwGood U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix w G → Ev w G) :
    prH (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ()
        ∧ ¬ JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
          bi InSat OutSat π ix G)
      ≤ (qa : ℝ≥0∞) * εmax + ((bV : ℝ≥0∞) * εmax + Bv) + collBound (qa + bV + nV) Dig
        + collBound (qa + bV + nV + 1) Dig :=
  (prH_rel_le (fun G : QB L → Dig => verifyReceipt (liftH G) V (Adv.run G) = some ())
      (JRelD U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        bi InSat OutSat π ix)
      (jwGood U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix)
      (fun G hv hg => jrelD_of_good U hU key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks
        (fun G => Adv.run G) ev X fams bi fH InSat OutSat π ix hBr hcsIO hFm hW h24 G
        (AccT.verifyReceipt_adapt (liftH G) V Ic (Adv.run G) hv) hg)).trans
    (jrun_sound_inst V Ic C Stp Wd εmax hF hround hstab hcov chs hwin ℓ hℓ nV hnV Bv hB Adv qa hA vOC bV hv
      (jwGood U key domain hs hL (iE V) (iR V Ic) (iB V) (iI V) (iBT V) (iJT V) blocks (fun G => Adv.run G) ev X
        fams bi fH InSat OutSat π ix) Ev hEv hacc)

end Inst

/-! ## Non-vacuity -/

section NonVac

/-- The fixture's relation: neither of `WinRun`'s two overlapping windows fires. -/
def fxRelR (H : Bool ⊕ (Fin 64 × Bool) → Fin 64) : Prop := ¬ fxEv false H ∧ ¬ fxEv true H

/-- **`prH_rel_le` with `AsmInst.fxSound`**: the bound moved to the relation's failure at `RunFS.tf`. -/
theorem fxRel :
    prH (fun H => True ∧ ¬ fxRelR H)
      ≤ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
        + collBound (1 + 0 + 3 + 1) (Fin 64) :=
  (prH_rel_le (fun _ => True) fxRelR (fun w H => ¬ fxEv w H)
    (fun _ _ hg => ⟨hg false, hg true⟩)).trans fxSound

/-- **The fixture's event has a member** at `RunFS.tfH` (window `true` fires, `AsmInst.fx_member`). -/
theorem fxRel_member : True ∧ ¬ fxRelR tfH := by
  refine ⟨trivial, fun ⟨h0, h1⟩ => ?_⟩
  obtain ⟨-, hn⟩ := fx_member
  exact hn (fun w => by cases w; exacts [h0, h1])

/-- The component's non-vacuity (gate convention): at `RunFS.tfH` the fixture's `hF` holds at `1/64`, the relation's
failure holds (`fxRel_member`) and the evaluated bound is `19/64 < 1`. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Bool ⊕ (Fin 64 × Bool) → Fin 64
  premises _ := ∀ c τ it, eF wvW c τ it ≤ tfE
  honestAccepts H := (True ∧ ¬ fxRelR H)
    ∧ ((1 : ℕ) : ℝ≥0∞) * tfE + (((0 : ℕ) : ℝ≥0∞) * tfE + (tfE + tfE)) + collBound (1 + 0 + 3) (Fin 64)
      + collBound (1 + 0 + 3 + 1) (Fin 64) < 1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨tfH, WinRun.wv_hF, fxRel_member, fx_bound_lt_one⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.RelInst

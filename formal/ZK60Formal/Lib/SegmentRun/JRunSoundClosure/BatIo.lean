/-
D108, the S bundle's window system (the J7 instance lane), item 2: **THE IO TWIN WINDOW** at the restated field
`SWIoS.hcIO_SS4` (ruling J7-io1 (a), the log-read IO schedule).

* generic (any block profile): **`wIO1 sxs`** (`CBFix.bUWd` with ONE sub-protocol family, the squeeze schedule `sxs`
  at `H`'s position `hdrLen + posH + 1`, error `scEps 1`), **`wIO1_is`** (an `IsBUWinRB` instance by construction),
  **`wIO1_ok`** (`WinOK` from the schedule's round condition (`Rbr`, `e ≤ 1`), its window (`hdrLen + posH + 1 < a`) and
  its frozen-state stability, as `WdRunJ.wDef_ok`);
* **`hwIO_BJ`**: `hcIO_SS4`'s `hw` VERBATIM at `wdB gS (BatWB.gBJS … (wIO := wIO1 … (sx k)) …) hi`, window
  `.inr (k, .io)`, with `sk k := fun _ => sqSk (sx k)`, `εmax k := scEps 1`;
* at S: **`ioSqS_win`** (`SWIo4.defJ4_win` at `prMS`), **`ioSqS_stab0`** (`SWIoS.ioSqS_stab` moved to the window start
  `hdrLen + posH + 1 = hdrLen + 11`), **`wIOS_ok`**: the IO window at `ioSqS` is `WinOK` (inputs `SWIoS.ioSqS_rbr`).

Named premises (none carries a conclusion): the run root's start `hc` and the offset `hoff` (window-system choices),
`hbij`. No probability bound beyond the window's own `1 · scEps 1`; the constant does not move.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatWB`'s.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatWB
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWIoS
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatIo

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.ProtocolClassify
open ZK60.J ZK60.J.Blk ZK60.J.Run
open ZK60.Lib ZK60.Lib.SegmentRun ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure
open ZK60.Circuit (gP GF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinCs
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinBF
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSq
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSc
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBURB (IsBUWinRB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBWd (WinOK winOK_bURB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBFix (bUWd bUWd_is)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JBW8 JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBStW (JStW4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.HdisJ (wdB)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WdRunJ (isBUWinRB_wdOf)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatWB (gBJS isBUWinRB_bndW)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBHs2 (prMS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBInst (jpS)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Exec.Block.Join.W16U1.Look (SgIxU1 PrIxU1 TbIxU1)
open scoped ENNReal

/-! ## 1. The IO window (generic) -/

section Gen

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)
variable (kB : Option Dig) (hk : Ks kB) (off : Option Dig → UInt64) (o : UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : JOut → List Link.Stp) (sH eI : ℕ)
variable {ι α : Type} (c : ι) (f : α → JOut) (Ap : OC (QB L) Dig α)
variable (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)

/-- **The IO window**: one sub-protocol family, the squeeze schedule `sxs` at `H`'s position, error `scEps 1`. -/
noncomputable def wIO1 (sxs : List (SqX K L)) : Wins Unit ι (ItF R Ks L) (QB L) Dig α :=
  bUWd R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI c (scEps 1) f 1
    (fun _ => sqAt U sxs (Ap.bind (fun a => OC.ret (f a)))) (fun _ => sqSk sxs)

theorem wIO1_is (sxs : List (SqX K L)) (st : ι → QB L) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) :
    IsBUWinRB R Ks pr kB hk off o Wf hW hW64 Zh sH (pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1) eI st domain hL 1
      (fun _ => sqAt U sxs (Ap.bind (fun a => OC.ret (f a)))) (fun _ => sqSk sxs) (scEps 1)
      (wIO1 U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap sxs) f () :=
  bUWd_is R Ks pr kB hk off o Wf hW hW64 Zh sH _ eI c _ f st domain hL hc 1 _ _

include hbij in
/-- **THE IO WINDOW IS `WinOK`** from its schedule's round condition, window and frozen-state stability. -/
theorem wIO1_ok (sxs : List (SqX K L)) (st : ι → QB L) (hinj : Function.Injective st)
    (hst : ∀ c, decodeLink (st c).2.1 = none) (hc : st c = (kB, ⟨startMsg domain, hL⟩)) (hoff : off kB = o)
    (hR : ∀ sx ∈ sxs, sx.Rbr ∧ sx.e ≤ 1)
    (hwin : ∀ sx ∈ sxs, pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1 < sx.a)
    (hstab : ∀ (G : QB L → Dig) (P P' : List (QB L × Dig)) (τ : List (ItB L × Dig)) (qs : List (QB L)),
      (chainEncB kB domain hs L hL).Chain G τ qs → τ.length = pr.hdrLen + (jRootHdr J.srcA J.srcH).posH + 1 →
      (∀ y ∈ qs, y ∈ P.map Prod.fst) → P <+: P' → (∀ e ∈ P', e.2 = G e.1) → ∀ sx ∈ sxs, ∀ ext : List (TItem × Dig),
        sx.St (proverLog (Ap.bind (fun a => OC.ret (f a))) P) (τ.map entB ++ ext)
          = sx.St (proverLog (Ap.bind (fun a => OC.ret (f a))) P') (τ.map entB ++ ext)) :
    WinOK (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
      (wIO1 U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap sxs) ((1 : ℕ) * scEps 1) eI () := by
  have hF := sqFacts U hbij sxs 1 (fun sx h => (hR sx h).1) (fun sx h => (hR sx h).2) (Ap.bind (fun a => OC.ret (f a)))
  exact winOK_bURB (hs := hs) hinj hst (fun _ _ => hF.1) (fun _ _ => hF.2.1) (fun _ _ => hF.2.2.1)
    (fun _ _ => hF.2.2.2) hoff (fun _ _ => sqW_win U _ _ _ hwin)
    (fun _ _ => sqStab0 U (fun x => Wf (x + o)) kB domain hs hL _ _ _ hwin hstab)
    (wIO1_is U R Ks pr kB hk off o Wf hW hW64 Zh sH eI c f Ap domain hL sxs st hc)

end Gen

/-! ## 2. At S -/

section AtS

variable {Hdr PB Θ : Type} {R0 : ClassifyRunPublicP shieldS0} (cfg : JDeployedConfigS Hdr PB Θ R0) (sJ : ClsStmt Hdr)
  (Lq : ℕ) (h64 : 64 ≤ Lq)
  {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
  (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hk' : Ks cfg.key)
  (off : Option Dig → UInt64) (o : Fin blocks → UInt64) (Wf : UInt64 → ℕ)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
  {ι α : Type} (c : ι) (fk : Fin blocks → α → JOut) (Ap : OC (QB Lq) Dig α)
  (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
  (Alk : Fin blocks → List (QB Lq × Dig) → SgIxU1 ⊕ (PrIxU1 ⊕ PrIxU1) → Tup K) (T : Fin blocks → TbIxU1 → Tup K)
  (mlk : Fin blocks → List (QB Lq × Dig) → TbIxU1 → K)
  (F4 : (k : Fin blocks) → Cuts3 Lq → List (QB Lq × Dig) → Option (List UInt8) → RootsO → (j : ℕ) → Seen →
    (Fin ((slotShape (jpS cfg sJ k.1).P j).1 + (slotShape (jpS cfg sJ k.1).P j).2.1) → K) → K)
  (DS : (k : Fin blocks) → ℕ → DefSched K Lq (jpS cfg sJ k.1).P)
  (gT : Fin blocks → JBW8 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α)
  (sx : Fin blocks → List (SqX K Lq))

/-- **S's IO windows**: `wIO1` at block `k`'s profile `prMS`, schedule `sx k`. -/
noncomputable def wIOS (k : Fin blocks) : Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α :=
  wIO1 U Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k) (eI k) c
    (fk k) Ap (sx k)

variable (gS : JStW4 → Wins Unit ι (ItF Rw Ks Lq) (QB Lq) Dig α) (hi : ℕ → ℕ)
  (st : ι → QB Lq) (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩))

include hc in
/-- **`hcIO_SS4`'S `hw` AT S'S BLOCK FAMILY** (`BatWB.gBJS` with `wIO := wIOS … sx`), window `.inr (k, .io)`,
`sk k := fun _ => sqSk (sx k)`, `εmax k := scEps 1`. -/
theorem hwIO_BJ : ∀ k : Fin blocks, IsBUWinRB Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k)
    Wf hW hW64 (Zh k) (sH k)
    ((prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl).hdrLen + (jRootHdr (jpS cfg sJ k.1).srcA (jpS cfg sJ k.1).srcH).posH
      + 1) (eI k) st cfg.domain hL 1 (fun _ => sqAt U (sx k) (Ap.bind (fun a => OC.ret (fk k a))))
    (fun _ => sqSk (sx k)) (scEps 1)
    (wdB gS (gBJS cfg sJ Lq h64 U hbij Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap hs hL Alk T mlk F4 DS
      (wIOS cfg sJ Lq U Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap sx) gT) hi)
    (fk k) (.inr (k, .io)) := fun k =>
  isBUWinRB_bndW rfl (isBUWinRB_wdOf _ ((.inr (k, .io)) : JWin5)
    (wIO1_is U Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k) (eI k)
      c (fk k) Ap cfg.domain hL (sx k) st hc))

end AtS

section AtSIo

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWIoS (ioSqS ioSqS_rbr ioSqS_stab)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.D4R (JcRD)

variable {Hdr PB Θ : Type} (Lq : ℕ) {R : ClassifyRunPublicP shieldS0}
  (cfg : JDeployedConfigS Hdr PB Θ R) (sJ : ClsStmt Hdr)
  {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] (U : K)
  (xJ : List (QB Lq × Dig) → Option (List UInt8) → ℕ → K)
  {kr : ℕ} {μ ι : Type} [Fintype μ] [DecidableEq μ] [Fintype ι] (RD : JcRD Lq kr μ ι)

/-- **S's IO schedule lies past `H`'s position** (`SWIo4.defJ4_win` at `prMS`). -/
theorem ioSqS_win (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (k : ℕ) (hk : k < blocks) :
    ∀ sx ∈ ioSqS Lq cfg sJ U xJ RD hs hL k hk,
      (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1
        < sx.a :=
  SWIo4.defJ4_win (prMS cfg sJ k hk (jpS cfg sJ k) rfl) 9 _ [21, 22] _ _

/-- **S's IO schedule's frozen-state stability at the window start** (`SWIoS.ioSqS_stab`; `posH = 10`). -/
theorem ioSqS_stab0 (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (k : ℕ) (hk : k < blocks) {β : Type} (A : OC (QB Lq) Dig β) :
    ∀ (G : QB Lq → Dig) (P1 P1' : List (QB Lq × Dig)) (τ : List (ItB Lq × Dig)) (qs : List (QB Lq)),
      (chainEncB cfg.key cfg.domain hs Lq hL).Chain G τ qs →
      τ.length = (prMS cfg sJ k hk (jpS cfg sJ k) rfl).hdrLen
        + (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH + 1 →
      (∀ y ∈ qs, y ∈ P1.map Prod.fst) → P1 <+: P1' → (∀ e ∈ P1', e.2 = G e.1) →
      ∀ sx ∈ ioSqS Lq cfg sJ U xJ RD hs hL k hk, ∀ ext : List (TItem × Dig),
        sx.St (proverLog A P1) (τ.map entB ++ ext) = sx.St (proverLog A P1') (τ.map entB ++ ext) := by
  intro G P1 P1' τ qs hch hl hq hpre hans
  have hp : (jRootHdr (jpS cfg sJ k).srcA (jpS cfg sJ k).srcH).posH = 10 := (jRootHdr_pos _ _).2.2.1
  exact ioSqS_stab Lq cfg sJ U xJ RD hs hL k hk A G P1 P1' τ qs hch (by rw [hl, hp]) hq hpre hans

/-- **S'S IO WINDOW IS `WinOK`** at S's log-read IO schedule `ioSqS` (`SWIoS.ioSqS_rbr`, `ioSqS_win`, `ioSqS_stab0`),
error `1 · scEps 1`. -/
theorem wIOS_ok (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
    (hs : decodeLink (startMsg cfg.domain) = none) (hL : (startMsg cfg.domain).length ≤ Lq)
    (Rw : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (hk' : Ks cfg.key)
    (off : Option Dig → UInt64) (o : Fin blocks → UInt64) (Wf : UInt64 → ℕ)
    (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (Zh : Fin blocks → JOut → List Link.Stp) (sH eI : Fin blocks → ℕ)
    {ιw α : Type} (c : ιw) (fk : Fin blocks → α → JOut) (Ap : OC (QB Lq) Dig α) (st : ιw → QB Lq)
    (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
    (hc : st c = (cfg.key, ⟨startMsg cfg.domain, hL⟩)) (hoff : ∀ k, off cfg.key = o k) (k : Fin blocks) :
    WinOK (forestJ Rw Ks Lq st hinj hst) (stepsF Rw Ks Lq off Wf hW hW64)
      (wIOS cfg sJ Lq U Rw Ks hk' off o Wf hW hW64 Zh sH eI c fk Ap
        (fun k => ioSqS Lq cfg sJ U xJ RD hs hL k.1 k.2) k) ((1 : ℕ) * scEps 1) (eI k) () :=
  wIO1_ok U hbij Rw Ks (prMS cfg sJ k.1 k.2 (jpS cfg sJ k.1) rfl) cfg.key hk' off (o k) Wf hW hW64 (Zh k) (sH k)
    (eI k) c (fk k) Ap cfg.domain hs hL _ st hinj hst hc (hoff k) (ioSqS_rbr Lq cfg sJ U xJ RD hs hL k.1 k.2)
    (ioSqS_win Lq cfg sJ U xJ RD hs hL k.1 k.2) (ioSqS_stab0 Lq cfg sJ U xJ RD hs hL k.1 k.2 _)

end AtSIo

/-! ## Non-vacuity -/

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} := BatWB.nonVacuitySpec

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := BatWB.nonVacuity

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatIo

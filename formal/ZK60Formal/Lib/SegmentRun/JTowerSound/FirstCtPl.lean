/-
D102 step 7, lane J7 tower soundness, the first rung's split (option (a)), part (3), ninth piece: **`FirstCtMsg.hrd_cov`'s
replay premises from the run and its listing** (`hqr`, `hpl`, `hfam`).

* `hLg_runF`: every query of the run prover's log is in the run's log (`RunFS.runF` is the prover followed by the
  forest replay);
* **`hqr_chs`** (`hrd_cov`'s `hqr`): a window chain whose heads are a prefix of a chain the run lists (`(r, hd) ∈ chs
  o`, the form of `FinJ4.jrun_JH4`'s `hwin`) has its start and every link query in the run's log, because `runF`
  recomputes every listed chain (`RunFS.chainOC_queries_sub_forest`, `chainOC_queries_prefix`);
* **`hpl_rep`** (`hrd_cov`'s `hpl`): the per-message plan and anchor chains from two memberships in the replay
  listing `rep` (`FirstCtRep.rep_chain`), with the listing's queries in a log `Lg` (`hrep`, `jrun_JH4`'s form) that the
  run's log contains (`hLg`); what stays named is the listing's SHAPE per parent message (which listed chains are the
  plan and the anchor, the absorbed digests `hiP`, `hiA`, the parent message `hm`, fuel);
* **`hrd_jB`**: `hrd_cov` at `J := jB` with `hqr` (from `jrun_JH4`'s `hwin` form) and `hfam` discharged: `CtFactsR`'
  per-message conjunct at J's first rung from the side events, `hpl` and the index bounds;
* **`hfam_jB`** (`hrd_cov`'s `hfam` at J's first rung `jB`, `FirstCtSt`'s instance): `BindWin.hdat_forest` with the
  positional reader's roots (`PosRd.haR_xOfJP`, `hhR_xOfJP`) named among the first `s` entries (`hdrLen < s`,
  `hdrLen + 10 < s`, `s ≤ a₁`).

Named premises (none carrying a conclusion): `hmem`, `hpre` (the window's heads a prefix of a listed chain), `hlist`
(the listing's shape per message), `hrep`, `hLg`, the index bounds of `hfam_jB`. No probability bound.

Witness (`nonVacuity`): `hqr_chs` at `RunFS`'s fixture (`tf`, `tfA`, `tfChs`, `tfH`: the listed chain `(false, [true,
true])`, heads `[true]`) gives the start and link queries in the run's log (`fxQr`); failure fixture `fxPre_fail`: the
prefix premise is not automatic (`[true, false]` is not a prefix of the listed heads).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtSt
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtMsg
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstCtRep

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstCtPl

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J.Blk ZK60.J.Run
open ZK60.Circuit (GF)
open ZK60.B6b.TowerExec (Role Shp)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF chainOC_queries_sub_forest
  chainOC_queries_prefix)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRep (rep_chain)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtMsg (hrd_cov)

/-! ## 1. The run's log holds the prover's and every listed chain's queries -/

section Log

variable {Q D ι It α : Type}

/-- **The run prover's queries are in the run's log.** -/
theorem hLg_runF (C : ChainEncF ι It Q D) (Stp : Steps It) (Ar : OC Q D α)
    (chs : α → List (ι × List It)) (G : Q → D) :
    ∀ z ∈ (Ar.runLog G).2.map Prod.fst, z ∈ ((runF C Stp Ar chs).runLog G).2.map Prod.fst := by
  intro z hz
  unfold runF
  rw [OC.runLog_bind, List.map_append]
  exact List.mem_append_left _ hz

/-- **`hrd_cov`'s `hqr`**: a chain whose heads are a prefix of a listed chain has its start and link queries in the
run's log. -/
theorem hqr_chs (C : ChainEncF ι It Q D) (Stp : Steps It) (Ar : OC Q D α)
    (chs : α → List (ι × List It)) (G : Q → D) (r : ι) (hds hd : List It) (hmem : (r, hd) ∈ chs (Ar.run G))
    (hpre : hds <+: hd) :
    ∀ y ∈ (C.toEnc r).start :: OC.queries G ((C.toEnc r).chainOCFrom (G (C.toEnc r).start) []
        (hds.flatMap Stp.items)),
      y ∈ ((runF C Stp Ar chs).runLog G).2.map Prod.fst := by
  intro y hy
  have h1 : y ∈ OC.queries G ((C.toEnc r).chainOC (hds.flatMap Stp.items)) := by
    rw [ChainEnc.chainOC, OC.queries_ask]
    exact hy
  have hp : hds.flatMap Stp.items <+: hd.flatMap Stp.items := by
    obtain ⟨t, rfl⟩ := hpre
    exact ⟨t.flatMap Stp.items, by rw [List.flatMap_append]⟩
  have h2 := chainOC_queries_sub_forest C Stp G (chs (Ar.run G)) (r, hd) hmem y
    (chainOC_queries_prefix (C.toEnc r) G hp y h1)
  show y ∈ OC.queries G (runF C Stp Ar chs)
  unfold runF
  rw [OC.queries_bind]
  exact List.mem_append_right _ h2

end Log

/-! ## 2. `hpl` from the replay listing -/

section Pl

variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable (W' : UInt64 → ℕ) (hW : ∀ k, 0 < W' k) (hW64 : ∀ k, W' k ≤ 2 ^ 64)

local notation "E" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sf" => stepsF R Ks L off W' hW hW64

/-- **`hrd_cov`'s `hpl` from the replay listing**: for every parent message the `c_T` window's head reads, two
memberships in `rep` (the plan and the anchor) with the absorbed digests, the parent message and fuel; their queries
in `Lg` (`hrep`) and `Lg` inside the run's log (`hLg`). -/
theorem hpl_rep {W α : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT : ℕ) (lbl : List UInt8)
    (rep : List (ι × List (ItF R Ks L))) (Lg : List (QB L × Dig))
    (hrep : ∀ q ∈ rep, ∀ z ∈ OC.queries G ((E q.1).chainOC (q.2.flatMap (Sf).items)), z ∈ Lg.map Prod.fst)
    (hLg : ∀ z ∈ Lg.map Prod.fst, z ∈ ((runF (forestJ R Ks L st hinj hst) (Sf) Ar chs).runLog G).2.map Prod.fst)
    (hlist : ∀ m, ctMsg lbl ((((E (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sf).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
      ∃ (cp ca : ι) (hdsP hdsA : List (ItF R Ks L)), (cp, hdsP) ∈ rep ∧ (ca, hdsA) ∈ rep
        ∧ absAtR (((E cp).chainFrom G [] (hdsP.flatMap (Sf).items)).map (toTE (toTFK R Ks L off))) iP
          = some ((E ca).lastD G ((E ca).chainFrom G [] (hdsA.flatMap (Sf).items)))
        ∧ absAtR (((E ca).chainFrom G [] (hdsA.flatMap (Sf).items)).map (toTE (toTFK R Ks L off))) iA
          = some ((E (Wd.root wB)).lastD G ((E (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sf).items)))
        ∧ digOf? m = some ((E cp).lastD G ((E cp).chainFrom G [] (hdsP.flatMap (Sf).items)))
        ∧ ((E cp).chainFrom G [] (hdsP.flatMap (Sf).items)).length + 1 ≤ f
        ∧ ((E ca).chainFrom G [] (hdsA.flatMap (Sf).items)).length + 1 ≤ f) :
    ∀ m, ctMsg lbl ((((E (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sf).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        (E cp).Chain G τp qsp
        ∧ (E ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ ((runF (forestJ R Ks L st hinj hst) (Sf) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ ((runF (forestJ R Ks L st hinj hst) (Sf) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some ((E ca).lastD G τa)
        ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA
          = some ((E (Wd.root wB)).lastD G ((E (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sf).items)))
        ∧ digOf? m = some ((E cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f := by
  intro m hm0
  obtain ⟨cp, ca, hdsP, hdsA, hmP, hmA, hiP, hiA, hm, hfp, hfa⟩ := hlist m hm0
  obtain ⟨hp, hqp⟩ := rep_chain (forestJ R Ks L st hinj hst) (Sf) G rep Lg hrep cp hdsP hmP
  obtain ⟨ha, hqa⟩ := rep_chain (forestJ R Ks L st hinj hst) (Sf) G rep Lg hrep ca hdsA hmA
  exact ⟨cp, ca, _, _, _, _, hp, ha, fun y hy => hLg y (hqp y hy), fun y hy => hLg y (hqa y hy), hiP, hiA, hm, hfp,
    hfa⟩

end Pl

/-! ## 3. `hfam` at J's first rung -/

section Fam

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ}
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
variable (tags : Role → MTag) (h64 : 64 ≤ L)
variable (sh : Shp) (hn : 0 < sh.width) (hnQ : sh.checks ≤ idxCnt sh.checks sh.checks * 4)
  (mw e kr B wT : ℕ) (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64) (a₁ a₂ : ℕ)
  (kk : Option Dig)
variable {S : ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type} {SrcC FP : Type}
  {Lay : ZK60.Layout.W16Layout S Ct Cw Cg Cj Cd Cf}
variable (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L) (off : Option Dig → UInt64)
variable (bi : BlkInst4 K L SrcC FP S Lay) (pr : JMProf bi.jp) (nA dA dH : ℕ) (pos : Fin (2 ^ sh.codeLog) → ℕ)
  (rows : ℕ) (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (sh.width + sh.pads) → K)
  (xW2 : List (QB L × Dig) → Dig → ℕ → K)

/-- J's first rung on the block's log with J's positional statement reader (`FirstCtSt`'s instance). -/
local notation "jB" => jfJL U hbij sh hn hnQ mw e kr B wT Wf a₁ a₂ kk
  (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) tags h64 bi.A
  (absDigC (chainEncB key domain hs L hL)) nA dA dH pos rows coef bi.jp.P xW2

/-- **`hrd_cov`'s `hfam` at J's first rung**: the bind's log-read data and U's log row at `jB` are frozen on a forest
root's step family at `s`, when both positional roots lie among the first `s` entries and `s ≤ a₁`. -/
theorem hfam_jB (s : ℕ) (hsa : s ≤ a₁) (hiA : bi.hdrLen < s) (hiH : bi.hdrLen + 10 < s) (c : ι) :
    JFamEq ((forestJ R Ks L st hinj hst).toEnc c) (toTFK R Ks L off) (stepsF R Ks L off Wf hW hW64) s
      (fun P Lr => ((jB).datB P ((jB).xOf₁ (Lr.take (jB).a₁)), (jB).uB P ((jB).xOf₁ (Lr.take (jB).a₁)))) :=
  ZK60.Lib.SegmentRun.JTowerSound.BindWin.hdat_forest R Ks L st hinj hst off key domain hs hL tags h64 bi.A U nA dA
    dH pos rows (CfJ coef bi.jp.P wT) (vfJ U bi.jp.P wT) aRJ hRJ (stepsF R Ks L off Wf hW hW64) s a₁ hsa c
    (xOfJP key labA labH bi.hdrLen (bi.hdrLen + 10) (clJC (L := L) pr key domain off bi.hdrLen)) labA labH
    (haR_xOfJP key labA labH _ _ s _ hiA) (hhR_xOfJP key labA labH _ _ s _ hiH)

local notation "Rn" => runF (forestJ R Ks L st hinj hst) (stepsF R Ks L off Wf hW hW64)
local notation "Ef" => ChainEncF.toEnc (forestJ R Ks L st hinj hst)
local notation "Sj" => stepsF R Ks L off Wf hW hW64

/-- **`CtFactsR`' per-message conjunct at J's first rung** (`FirstCtMsg.hrd_cov` at `J := jB`, with `hqr` from the
run's listing (`hqr_chs` at `jrun_JH4`'s `hwin` form) and `hfam` from `hfam_jB`). -/
theorem hrd_jB {W α : Type} (Wd : Wins W ι (ItF R Ks L) (QB L) Dig α) (w wB : W) (Ar : OC (QB L) Dig α)
    (chs : α → List (ι × List (ItF R Ks L))) (G : QB L → Dig) (iP iA f aT : ℕ) (lbl : List UInt8)
    (hng : ¬ FreshHitQ (guessTgtJ R Ks st hinj hst) (((Rn) Ar chs).runLog G).2)
    (hnc : NoCollL (((Rn) Ar chs).runLog G).2)
    (hwin : ∃ hd, (Wd.root wB, hd) ∈ chs (Ar.run G) ∧ Wd.heads wB (Ar.run G) <+: hd)
    (s : ℕ) (hsa : s ≤ a₁) (hiA : bi.hdrLen < s) (hiH : bi.hdrLen + 10 < s)
    (hl : s ≤ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length)
    (hfr : ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length + 1 ≤ f)
    (hpl : ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF R Ks L × Dig)) (qsp qsa : List (QB L)),
        (Ef cp).Chain G τp qsp
        ∧ (Ef ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ (((Rn) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (toTE (toTFK R Ks L off))) iP = some ((Ef ca).lastD G τa)
        ∧ absAtR (τa.map (toTE (toTFK R Ks L off))) iA
          = some ((Ef (Wd.root wB)).lastD G ((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)))
        ∧ digOf? m = some ((Ef cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f) :
    ∀ m, ctMsg lbl ((((Ef (Wd.root w)).chainFrom G []
        ((Wd.heads w (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take aT) = some m →
      stM (jB) R Ks off st hinj hst ((Rn) Ar chs) iP iA f lbl (((Rn) Ar chs).runLog G).2 m
        = (jB).childX (((Ef (Wd.root wB)).chainFrom G []
          ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off)))
      ∧ (jB).datB (cutL ((Rn) Ar chs) lbl (((Rn) Ar chs).runLog G).2 m)
          ((jB).xOf₁ ((((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take (jB).a₁))
        = (jB).datB (((Rn) Ar chs).runLog G).2
          ((jB).xOf₁ ((((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)).map (toTE (toTFK R Ks L off))).take (jB).a₁)) := by
  obtain ⟨hd, hmem, hpre⟩ := hwin
  exact hrd_cov R Ks off st hinj hst (jB) Wf hW hW64 Wd w wB Ar chs G iP iA f aT lbl hng hnc
    (hqr_chs (forestJ R Ks L st hinj hst) (Sj) Ar chs G (Wd.root wB) _ hd hmem hpre) (Sj) s
    (hfam_jB U hbij R Ks st hinj hst tags h64 sh hn hnQ mw e kr B wT Wf hW hW64 a₁ a₂ kk key domain hs hL off bi pr
      nA dA dH pos rows coef xW2 s hsa hiA hiH (Wd.root wB)) hl hfr hpl

end Fam

/-! ## Fixtures -/

section NonVac

open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (tf tfA tfChs tfH)

/-- The fixture's run lists the chain `(false, [true, true])`. -/
theorem fxMem : (false, [true, true]) ∈ tfChs (tfA.run tfH) := List.mem_singleton.mpr rfl

/-- **Witness**: `hqr_chs` at `RunFS`'s fixture (heads `[true]`, a prefix of the listed `[true, true]`): the start and
link queries of the window chain are in the run's log. -/
theorem fxQr : ∀ y ∈ (tf.toEnc false).start :: OC.queries tfH ((tf.toEnc false).chainOCFrom
    (tfH (tf.toEnc false).start) [] (([true] : List Bool).flatMap (ZK60.Lib.oneSteps Bool).items)),
    y ∈ ((runF tf (ZK60.Lib.oneSteps Bool) tfA tfChs).runLog tfH).2.map Prod.fst :=
  hqr_chs tf (ZK60.Lib.oneSteps Bool) tfA tfChs tfH false [true] [true, true] fxMem ⟨[true], rfl⟩

/-- **Failure fixture**: the prefix premise is not automatic. -/
theorem fxPre_fail : ¬ (([true, false] : List Bool) <+: [true, true]) := by
  rintro ⟨t, ht⟩
  simp at ht

/-- The component's non-vacuity (gate convention, module header): `fxQr` (`hqr_chs`'s premises jointly at `RunFS`'s
fixture); failure fixture `fxPre_fail`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (([true, false] : List Bool) <+: [true, true])
  honestAccepts _ := ∀ y ∈ (tf.toEnc false).start :: OC.queries tfH ((tf.toEnc false).chainOCFrom
    (tfH (tf.toEnc false).start) [] (([true] : List Bool).flatMap (ZK60.Lib.oneSteps Bool).items)),
    y ∈ ((runF tf (ZK60.Lib.oneSteps Bool) tfA tfChs).runLog tfH).2.map Prod.fst

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxPre_fail, fxQr⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.FirstCtPl

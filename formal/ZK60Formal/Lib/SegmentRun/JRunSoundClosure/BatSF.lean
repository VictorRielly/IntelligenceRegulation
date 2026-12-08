/-
Profile J v2 (D109), lane J7 instance, ruling (a) on the first-rung S-instance finding, layer E (part 4): **`hcFirst`
in the exact form of `BundleLG.J7DataTQG`'s field at S's objects** (the twin of `BatZF.hcFirst_fldGZ`, hence of
`BatFldG.hcFirst_fldG`, with the bind window's heads at a whole-step parse `Z`, ruling J7-24 (a)).

* **`FstBatS`**: the per-oracle data of the forest-native `hbat` at S (`BatSF1.hbat_jBFS`'s premises at block `k`),
  every object S's: the source map and the claim count at the block's own parameters `(b4 k).jp.P`, the mask check
  `maskFieldR lrV2`, the first rung `firstBlockR lrV2`, the salted W2 goodness `W2GoodAS`, `TowVR lrV2`, the side
  event `EvFirstAHS` with the salted verifier part `firstVJS`; the lane bounds `hLa`, `hLh` (`32 + 8·lanes ≤ L`) are
  parameters;
* **`hcFirst_fldGS`**: the field at block `k`, for every later chain family `LC`, every run families, prover `Adv`
  and replay pass `vOC`, at `Rm := fun _ => false` and `Xw (.inr (k, .first)) := XwF … X0`, from
  `BatSD.hcFirst_jBXZ` at S's extractor `BatRX.cxSR` and S's block parameters (`hPeq : (b4 k).jp.P = jPkR lrV2 ..`),
  with `hbat := BatSF1.hbat_jBFS` (its first rung `jfIG` is the block's own first rung by `BatSC.jfJLG_lsc`). The
  windows (`hwT`, `hwB`), the code tie (`hcode`, `htie` at `VxAJG`/`VxHJG (cxSR ..)`) are at that first rung.

Named premises (none carrying a conclusion): the windows and head shapes, the code tie, `hbiA`, `hn'`, `hwin`, and
per oracle under `RunAcc ∧ evFirstG ∧ ¬ bndOf ∧ ¬ XwF`: `GdLen` (`hgl`), `BindHdZ` (`hbh`), `MsgIn` (`hmsg`),
`FstBatS` (`hBatData`). No probability bound; the constant does not move (the side event's term is
`BatRE.evFirstAHS_bound`, v1's).

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the shared
rule and has the header's operations; failure control: the unit-step form does not parse).

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSF1
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatSD
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.BatZF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option quotPrecheck false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF

open ZK60 ZK60.Sound ZK60.Exec ZK60.Exec.Block ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Exec.Link (merkleEncV)
open ZK60.Circuit (GF gP)
open ZK60.B6b.TowerExec (Role Shp FirstBlock FirstRungP BlockCfg NIt NItB firstOpeningProfile decodeTower)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound
open ZK60.Lib.SegmentRun.JHonest
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (ChainEncF Wins runF)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.AsmInst (runP)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.Base (BlkInst4)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.First (FirstExpandOC)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BridgeH.Run (jcAtH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FinJ4 (jb4At)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBBind (JWin5)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SharpFS (NoCollL)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.FirstJ (jfJL layX)
open ZK60.Lib.SegmentRun.JTowerSound.BatFinJ (jfI)
open ZK60.Lib.SegmentRun.JTowerSound.BatAliveJ (jfBatLab)
open ZK60.Lib.SegmentRun.JTowerSound.FirstVJ (firstVJ)
open ZK60.Lib.SegmentRun.JTowerSound.HrecvJ (xW2D)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2Any (Vw2A W2GoodA)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtRd (ctMsg absAtR)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtSub (stM cutL batCt csT skT)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtOrd (guessTgtJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstCtAsm (XwF GdLen BindHd MsgIn)
open ZK60.Lib.SegmentRun.JTowerSound.BindWin (bindCs)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (evWin bndOf HdShape)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatTwJ (TowV TowHd)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh JAccWG evFirstG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFstG (hbat_jBFG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatDoomG (hcFirst_jBG)
open scoped ENNReal
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatFldG (FstBatG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZB (BindHdZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZF1 (hbat_jBFGZ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatZD (hcFirst_jBGZ)

open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2 jPkR maskFieldR firstBlockR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBLw (W2GoodAS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CenSrcSJ (Vw2AS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRE (EvFirstAHS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRX (cxSR VxAJG VxHJG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatRJ (jfJLG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSV (firstVJS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSC (jfIG jfJLG_lsc)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatST (TowVR)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF1 (hbat_jBFS)
open ZK60.Lib.SegmentRun.JRunSoundClosure.BatSD (hcFirst_jBXZ)

section Fld

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hU : U ^ 2 = algebraMap GF K 7) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable (Ks : Option Dig → Prop) [DecidablePred Ks] {L : ℕ} (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (Wf : UInt64 → ℕ) (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
variable {SrcC : Type} {S : ℕ → ZK60.Block.BlockShape} {Ct Cw Cg Cj Cd Cf : Type}
  {Lay : (k : ℕ) → ZK60.Layout.W16Layout (S k) Ct Cw Cg Cj Cd Cf}
  (b4 : (k : ℕ) → BlkInst4 K L SrcC FirstRungP (S k) (Lay k)) (k : Fin blocks) (pr : JMProf (b4 k.1).jp)
  (P : JSegP)
variable (hn : 0 < P.G.a.width) (hnQ : P.G.a.checks ≤ idxCnt P.G.a.checks P.G.a.checks * 4) (e B : ℕ)
variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
variable (tags : Role → MTag) (h64L : 64 ≤ L)
  {μ : Type} (ro : Role) (dep kv rw2 nw : ℕ) (hrw : 32 + 8 * nw ≤ L) (enc : (μ → K) →ₗ[K] (Fin (2 ^ dep) → K)) (eW : ℕ)
  (rowOf : ℕ → (Fin kv → Bool)) (colOf : ℕ → μ)
  (rA rH Q : ℕ) (hle : 2 ^ 20 ≤ P.G.a.width + P.G.a.pads) (a₁ a₂ : ℕ)
variable (LC : (HIn → Dig) → LaterCh)

/-- The forest under `Rm := fun _ => false`. -/
local notation "Fo" => forestJ (fun _ => false) Ks L st hinj hst
local notation "Sj" => stepsF (fun _ => false) Ks L off Wf hW hW64
local notation "Ef" => ChainEncF.toEnc (forestJ (fun _ => false) Ks L st hinj hst)
local notation "Tk" => toTE (toTFK (fun _ => false) Ks L off)

/-- S's first rung at the block's own parameters `(b4 k).jp.P` and S's extractor (`BatSD.hcFirst_jBXZ`'s `jB`). -/
local notation "jL" => jfJLG U hbij (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B P.wT Wf a₁ a₂
  (some P.kOpen) (xOfJP P.key labA labH (b4 k.1).hdrLen ((b4 k.1).hdrLen + 10)
    (clJC (L := L) pr P.key domain off (b4 k.1).hdrLen)) (b4 k.1).A
  (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog (fun j => (j : ℕ))
  (P.G.a.rows + P.G.h.rows) (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
  (b4 k.1).jp.P (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw))

/-- **The per-oracle data of the forest-native `hbat`** (`BatFstG.hbat_jBFG`'s premises at block `k`, the `.first`
window `.inr (k, .first)`, the bind window `wB`, the run prover `Ar`): a run header `o` at the constant windows
(`i0J pr o = a₁`, `aT = 10`, `a₃ = 9 + n2J P o + wB`), the bind window's heads and statement bridge inputs, J's
generic acceptance at `LC` and the installed first rung's ties, and `TowHd` on the `.first` window's heads; the
bind window's heads at ANY whole-step parse `Z` of the run through `M` (`hZ`, `h1ok` at `Z`; twin of
`BatFldG.FstBatG`). -/
def FstBatS (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L) {α : Type} (Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α) (wB : JWin5)
    (Ar : OC (QB L) Dig α) (chs : α → List (ι × List (ItF (fun _ => false) Ks L))) (iP iA f aT a₃ : ℕ)
    (lbl : List UInt8) (G : QB L → Dig) : Prop :=
  ∃ o : JHd, i0J pr o = a₁ ∧ aT = 10 ∧ a₃ = 9 + n2J P o + P.wB
    ∧ (∃ hd, (Wd.root wB, hd) ∈ chs (Ar.run G) ∧ Wd.heads wB (Ar.run G) <+: hd)
    ∧ st (Wd.root wB) = (P.key, ⟨startMsg domain, hL⟩)
    ∧ (∃ (Z : List Link.Stp) (rB : List (NItB (fun _ => false) L)),
      Link.stpsOps Z = Link.stpsOps (vSJ pr o.jo)
      ∧ Link.StpOK (fun c => Wf (c + off P.key)) 0 (Z ++ (bindAb o ++ [.sq P.wT]))
      ∧ (Wd.heads wB (Ar.run G)).map Subtype.val
        = nHeads (fun _ => false) L P.key 0 (Z ++ (bindAb o ++ [.sq P.wT])) ++ rB)
    ∧ (∃ s : ℕ, s ≤ i0J pr o ∧ (b4 k.1).hdrLen < s ∧ (b4 k.1).hdrLen + 10 < s
      ∧ s ≤ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length)
    ∧ ((Wd.heads wB (Ar.run G)).flatMap (Sj).items).length + 1 ≤ f
    ∧ (∀ m, ctMsg lbl ((((Ef (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m →
      ∃ (cp ca : ι) (τp τa : List (ItF (fun _ => false) Ks L × Dig)) (qsp qsa : List (QB L)),
        (Ef cp).Chain G τp qsp
        ∧ (Ef ca).Chain G τa qsa
        ∧ (∀ y ∈ qsp, y ∈ ((runF (Fo) (Sj) Ar chs).runLog G).2.map Prod.fst)
        ∧ (∀ y ∈ qsa, y ∈ ((runF (Fo) (Sj) Ar chs).runLog G).2.map Prod.fst)
        ∧ absAtR (τp.map (Tk)) iP = some ((Ef ca).lastD G τa)
        ∧ absAtR (τa.map (Tk)) iA
          = some ((Ef (Wd.root wB)).lastD G ((Ef (Wd.root wB)).chainFrom G []
            ((Wd.heads wB (Ar.run G)).flatMap (Sj).items)))
        ∧ digOf? m = some ((Ef cp).lastD G τp)
        ∧ τp.length + 1 ≤ f ∧ τa.length + 1 ≤ f)
    ∧ (∃ m0, ctMsg lbl ((((Ef (Wd.root (.inr (k, .first)))).chainFrom G []
        ((Wd.heads (.inr (k, .first)) (Ar.run G)).flatMap (Sj).items)).map (Tk)).take aT) = some m0)
    ∧ P.G.a.width = BlockSources.shieldA.width
    ∧ ∃ (fR : SrcC → FirstBlock FirstRungP) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc),
      (b4 k.1).A.run G = o.jo
      ∧ JAccWG LC P.key domain { (b4 k.1).jp with first := fR } k.1 (b4 k.1).hdrLen G o.jo bga rs acc
      ∧ BlockSources.mapShieldClaims acc.claims.a acc.claims.h (b4 k.1).jp.P.logupSumClaim = some o.src
      ∧ 2502 ≤ rA ∧ 2604 ≤ rH ∧ 76 ≤ 2 ^ P.G.k
      ∧ (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT
      ∧ P.G.a.rows = 36 ∧ P.G.uWords ≤ P.G.a.width ∧ 1 + 2 * P.G.k ≤ P.G.uWords + P.G.a.pads
      ∧ P.G.a.width < 2 ^ 64 ∧ P.G.a.width + P.G.a.pads + (1 + 2 * P.G.k) ≤ P.G.w2.rows * P.G.w2.width
      ∧ (b4 k.1).jp.P.maskVerify = maskFieldR lrV2 pr.tag pr.S
      ∧ (∀ i, i < o.jo.2.slots.length → 1 ≤ (slotShape (b4 k.1).jp.P i).2.2)
      ∧ ∃ (C : BlockCfg) (nttLog : ℕ) (E : FirstExpandOC L) (scJ : SrcC),
        (b4 k.1).jp.srcEval acc.claims.a acc.claims.h (b4 k.1).jp.P.logupSumClaim = some scJ
        ∧ fR scJ = firstBlockR lrV2 (liftH G) tags P.G P.kOpen nttLog P.z o.src (E.expandH (liftH G))
        ∧ (b4 k.1).jp.tags = tags ∧ (b4 k.1).jp.cfg = C ∧ o.jo.2.aRoot = o.aRoot ∧ o.jo.2.hRoot = o.hRoot
        ∧ acc.claims.a.map Block.ZClaim.value = o.va ∧ acc.claims.h.map Block.ZClaim.value ++ [Fp2.zero] = o.vh
        ∧ C.kOpen = P.kOpen ∧ C.later = P.Gg ∧ C.allowZero = P.zB ∧ P.wT = o.va.length + o.vh.length
        ∧ ∃ pk : Dig, P.key = some pk
          ∧ (blkTr domain pr (liftH G) P o).counter = UInt64.ofNat P.cnt
          ∧ (∀ bytes, o.jo.1.2 = some bytes → ∀ fp tail,
              decodeTower C.later (E.expandH (liftH G) o.aRoot o.hRoot) bytes = some (fp, tail) → fp = o.rung)
          ∧ P.m2 = idxCnt P.G.a.checks P.G.a.checks ∧ P.wB = 1 + 2 * o.rung.cols.length
          ∧ W2GoodAS tags h64L P.key domain { (b4 k.1).jp with first := fR } (b4 k.1).A U ro dep kv rw2 nw hrw enc eW
            rowOf colOf G
          ∧ P.G.a.role = .a ∧ P.G.h.role = .h
          ∧ P.G.a.rows + P.G.h.rows ≤ 2 ^ P.G.k
          ∧ (∀ it ∈ opItems 0 (Link.stpsOps (vSJ pr o.jo ++ (bindAb o ++ [.sq P.wT]))),
            NIt.Fits (fun _ => false) L (.std P.key it))
          ∧ (∃ hLT : (startMsg (ascii firstOpeningProfile)).length ≤ L,
            st (Wd.root (.inr (k, .first))) = (some P.kOpen, ⟨startMsg (ascii firstOpeningProfile), hLT⟩))
          ∧ (∀ tgt pt gens, TowVR lrV2 (liftH G) domain pr tags P o pk tgt pt gens →
            TowHd (liftH G) domain pr P o pk (fun _ => false) Ks off Wf (Wd.heads (.inr (k, .first)) (Ar.run G))
              tgt pt gens)
          ∧ ¬ EvFirstAHS tags L h64L (absDigC (chainEncB P.key domain hs L hL)) P.G.a.lanes P.G.h.lanes hLa hLh
            (b4 k.1).A (fun o' => o'.2.aRoot) (fun o' => o'.2.hRoot)
            (firstVJS tags L h64L C.later E P.G.a.checks P.G.a.lanes P.G.h.lanes hLa hLh P.G.a.codeLog P.G.h.codeLog) G

include hU in
/-- **`hcFirst` IN THE EXACT FORM OF `BundleLG.J7DataTQG`'S FIELD** (module header), at block `k`, for every later
chain family `LC`, run families, prover `Adv` and replay pass `vOC`, at `Rm := fun _ => false` and
`Xw (.inr (k, .first)) := XwF … X0`. -/
theorem hcFirst_fldGS {Sg : Sig} (E : (QB L → Dig) → Entry Sg) (R : (QB L → Dig) → RunSteps Sg)
    (Bs : (QB L → Dig) → BlockSteps Sg) (I : (QB L → Dig) → StageSteps Sg)
    (BT : (QB L → Dig) → ZK60.B6b.BlockTowerIface Sg.TS Sg.CS Sg.Dig Sg.SrcClaims Sg.TowerProof)
    (JT : (QB L → Dig) → ZK60.B6b.TowerIface Sg.TS Sg.CS Sg.Dig Sg.WideClaims Sg.JointProof)
    (segs : (QB L → Dig) → List Sg.Bytes) {β α : Type} (Adv : OC (QB L) Dig β) (vOC : β → OC (QB L) Dig α)
    (key : Option Dig) (hkeyP : P.key = key)
    (hPeq : (b4 k.1).jp.P = jPkR lrV2 tag ioIn ioOut checkOpening Rp k.1)
    (hLa : 32 + 8 * P.G.a.lanes ≤ L) (hLh : 32 + 8 * P.G.h.lanes ≤ L)
    {Wd : Wins JWin5 ι (ItF (fun _ => false) Ks L) (QB L) Dig α} {hdw hdB : α → List (ItF (fun _ => false) Ks L)}
    {εmax εB : ℝ≥0∞} {sHd sEnt sHdB : ℕ} {kT : Option Dig} {domT : List UInt8} {hLT : (startMsg domT).length ≤ L}
    (iP iA f aT a₃ : ℕ) (lbl : List UInt8) (chs : α → List (ι × List (ItF (fun _ => false) Ks L)))
    (hsT : sEnt < aT) (haT : aT ≤ a₃) (ha : 0 < a₁)
    (hwT : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jL) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP Adv vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jL) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)))
    (hwB : IsLWinK2 (fun _ => false) Ks st P.key domain hL off Wf (bindCs (jL)) [⟨a₁, (jL).R₁, (jL).errB⟩] εB sHdB
      (a₁ - 1) Wd hdB (.inr (k, .bind)))
    (hshT : HdShape hdw (Sj) sHd sEnt) (hshB : HdShape hdB (Sj) sHdB (a₁ - 1))
    (hwin : ∀ w o', ∃ hd, (Wd.root w, hd) ∈ chs o' ∧ Wd.heads w o' <+: hd)
    (fH : (HIn → Dig) → SrcC → FirstBlock FirstRungP)
    (encG : (Fin (P.G.a.width + P.G.a.pads) → GF) →ₗ[GF] (Fin (2 ^ P.G.a.codeLog) → GF))
    (hcode : ExtCode (jL).enc encG e)
    (htie : ∀ c4 jr, CsTieR (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
      (isAJ P.G.k P.G.a.lanes) encG e (VxAJG (cxSR tags L h64L) P.G.a.lanes P.G.a.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (VxHJG (cxSR tags L h64L) P.G.a.lanes P.G.h.lanes P.G.a.codeLog P.G.h.codeLog
        (fun j : Fin (2 ^ P.G.a.codeLog) => (j : ℕ)) P.G.k (P.G.a.rows + P.G.h.rows))
      (fun cu rt => (b4 k.1).csX4 cu c4 jr rt))
    (fk : α → JOut) (hbiA : (b4 k.1).A = (runP Adv vOC).bind (fun a => OC.ret (fk a)))
    (hn' : ∀ G, ∀ bga rs acc, JAccWG LC P.key domain { (b4 k.1).jp with first := fH (liftH G) } k.1 (b4 k.1).hdrLen G
      ((b4 k.1).A.run G) bga rs acc → (towerClaims (b4 k.1).jp.P acc).length ≤ P.wT)
    (X0 : (QB L → Dig) → Prop) (wB : JWin5)
    (hgl : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      GdLen (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ P.key off Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP Adv vOC) sEnt aT a₃ kT G)
    (hbh : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      BindHdZ (fun _ => false) Ks Wf a₁ P.key off (b4 k.1) pr Wd (.inr (k, .bind)) (runP Adv vOC) G)
    (hmsg : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      MsgIn (fun _ => false) Ks st hinj hst Wf hW hW64 a₁ off (b4 k.1) Wd (.inr (k, .first)) (.inr (k, .bind))
        (runP Adv vOC) chs iP iA f aT lbl G)
    (hBatData : ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      ¬ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G →
      FstBatS U Ks off st hinj hst Wf hW hW64 domain hs hL b4 k pr P tags h64L ro dep kv rw2 nw hrw enc eW rowOf
        colOf rA rH a₁ LC hLa hLh Wd wB (runP Adv vOC) chs iP iA f aT a₃ lbl G) :
    ∀ G, RunAcc E R Bs I BT JT blocks segs G →
      evFirstG LC U key domain hs hL k.1 (jcAtH (jb4At key domain hs hL b4 G k.1) fH G) G →
      ¬ bndOf (evWin (Fo) (Sj) Wd (runP Adv vOC) chs) k.1 G →
      evWin (Fo) (Sj) Wd (runP Adv vOC) chs (.inr (k, .first)) G
        ∨ XwF (fun _ => false) Ks st hinj hst Wf hW hW64 off (runP Adv vOC) chs X0 G := by
  subst hkeyP
  have hwT' : IsLWinK2 (fun _ => false) Ks st kT domT hLT off Wf
      (csT (jL) (fun _ => false) Ks off st hinj hst (runF (Fo) (Sj) (runP Adv vOC) chs) iP iA f lbl aT a₃
        (jfBatLab (some P.kOpen)))
      (skT (jL) aT a₃ (jfBatLab (some P.kOpen))) εmax sHd sEnt Wd hdw (.inr (k, .first)) := by
    exact hwT
  have hwB' : IsLWinK2 (fun _ => false) Ks st P.key domain hL off Wf (bindCs (jL)) [⟨a₁, (jL).R₁, (jL).errB⟩] εB
      sHdB (a₁ - 1) Wd hdB (.inr (k, .bind)) := by
    exact hwB
  have hcode' : ExtCode (jL).enc encG e := by
    exact hcode
  refine hcFirst_jBXZ U hbij (fun _ => false) Ks st hinj hst (cxSR tags L h64L) P.G.a hn hnQ P.G.uWords e P.G.k B
    P.wT Wf hW hW64 a₁ a₂ (some P.kOpen) P.key domain hs hL off (b4 k.1) pr P.G.a.lanes P.G.h.lanes P.G.a.codeLog
    P.G.h.codeLog
    (fun j => (j : ℕ)) (P.G.a.rows + P.G.h.rows)
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA P.G.k Q)) (layX hle (jcLayH P.G.k Q)))
    (xW2D enc eW rowOf colOf P.G.w2.width (Vw2AS tags L h64L U ro dep kv rw2 nw hrw)) LC
    k iP iA f aT a₃ lbl (jfBatLab (some P.kOpen)) (runP Adv vOC) chs hsT haT ha hwT' hwB' hshT hshB
    hwin fH encG hcode' htie fk hbiA hn'
    (RunAcc E R Bs I BT JT blocks segs)
    (fun G => evFirstG LC U P.key domain hs hL k.1 (jcAtH (jb4At P.key domain hs hL b4 G k.1) fH G) G)
    X0 (fun G h => h) hgl hbh hmsg ?_
  intro G hAcc hBad hNbd hNx
  rw [hPeq, jfJLG_lsc (h := BatSP.jPkR_lsc tag ioIn ioOut checkOpening Rp lrV2 k.1)]
  have hng : ¬ FreshHitQ (guessTgtJ (fun _ => false) Ks st hinj hst)
      ((runF (Fo) (Sj) (runP Adv vOC) chs).runLog G).2 := fun h => hNx (Or.inl h)
  have hnc : NoCollL ((runF (Fo) (Sj) (runP Adv vOC) chs).runLog G).2 :=
    Classical.byContradiction fun h => hNx (Or.inr (Or.inl h))
  obtain ⟨o, hio, haT10, ha₃, hwinB, hrootB, ⟨Z, rB, hZ, h1ok, hFvB⟩, ⟨s0, hsa, hiA, hiH, hlS⟩, hfr, hpl, ⟨m0, hm0⟩, hsw, fR, bga,
    rs, acc, hAo, hWa, hsrc, hrA, hrH, hkr, hnw, hrows, hmw, hu2, h64a, hfit, hPm, hd1, C, nttLog, E', scJ, hse, hf,
    htg, hcf, hoA, hoH, hva, hvh, hkO, hGg, hzB, hwT'', pk, hpk, hsq, hdec, hm2, hwB'', hW2, hra, hrh,
    hrowsK, h1fit, ⟨hLT', hrootT⟩, hTow, hXAH⟩ := hBatData G hAcc hBad hNbd hNx
  have h := hbat_jBFS U hU hbij (fun _ => false) Ks off st hinj hst Wf hW hW64 domain hs hL (b4 k.1) pr P o hn hnQ
    e B tag ioIn ioOut checkOpening Rp tags h64L ro dep kv rw2 nw hrw enc eW rowOf colOf rA rH Q hle k.1 a₂ LC
    Wd (.inr (k, .first)) wB (runP Adv vOC) chs G iP iA f aT a₃ lbl fk hbiA hng hnc hwinB hrootB rB Z hZ hFvB s0
    hsa hiA hiH hlS hfr hpl m0 hm0 hsw fR bga rs acc hAo hWa hPeq hsrc hrA hrH hkr hnw hrows hmw hu2 h64a hfit hPm
    hd1 C nttLog E' scJ hse hf htg hcf hoA hoH hva hvh hkO hGg hzB hwT'' pk hpk hsq hdec hm2 hwB'' hW2 hra hrh hLa hLh
    hrowsK h1ok h1fit hLT' hrootT hTow haT10 ha₃ hXAH
  rw [hio] at h
  exact h

end Fld

/-! ## Non-vacuity -/

section NonVac

/-- The component's non-vacuity (gate convention): `BatZB`'s, at block `1` (the header parse `zhJ` parses under the
shared rule and has the header's operations; failure control: the unit-step form does not parse). No probability
bound. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := BatZB.nonVacuitySpec.Fixture
  premises x := BatZB.nonVacuitySpec.premises x
  honestAccepts x := BatZB.nonVacuitySpec.honestAccepts x

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec := by
  obtain ⟨x, h1, h2⟩ := BatZB.nonVacuity
  exact ⟨x, h1, h2⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatSF

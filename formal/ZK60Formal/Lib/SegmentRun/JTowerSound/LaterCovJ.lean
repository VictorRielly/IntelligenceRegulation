/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L32 (record item 3, first part):
**the cover of J's later window at the cut readers**: on an accepting later chain (the executable's facts named, as in
`LaterPos.ljSix_pos`), either the window's RunFS event holds or one of the six column links fails.

* `cov6` (logic): an event implied by six links holds, or one link fails;
* **`ljCoverJ`**: at J's cut-reader schedule `LaterFamJ.ljCsF` (`Vn`, `un`, `Dn` := `cutRdD` at the messages, `Vr`,
  `ur` := `oRd` at W2's root, `Mn` := `oRd` at BASE's mask root `absAt hdr (aB − 1)`), on the executable's accepting
  first rung, W2, W3 and BASE (`ljSix_pos`'s named facts, BASE's target link `hT` REMOVED: it is
  `LaterTgtJ.ljT_exec`'s conclusion) and the window facts (`IsLWinK2`, the head shape, the chain reading `hτC`, the
  header guard `hgd`, `LaterEvJ.ljEvJ`'s): the window's event (not escaped at its head start, escaped at its end), OR
  one of the SIDE EVENTS
  - `¬ hF2`: W2's extracted table at W2's drawn positions is not W2's opened columns' folded value,
  - `¬ hUu2`: W2's extracted U row at those positions is not the opened columns' U value,
  - `¬ hF3`, `¬ hUu3`: W3's likewise (W3's table is W2's next data at the cut readers),
  - `¬ hD`: BASE's extracted data row at BASE's positions is not BASE's opened column's `d`,
  - `¬ hM`: BASE's extracted mask row (read at BASE's mask root) is not the opened column's `m`.
  Each link is an extraction fact at the opened, authenticated columns (`laterCols`, `verifyBase`), so each failure is
  a Merkle extraction failure at `absOf := LaterFamJ.absAny` (`B6bFirstW2.firstW2_extract_fail`-shaped); their
  inclusions into those events are the next piece.

The event case is `ljEvJ` with `hE := ljSix_pos` at the cut readers and `hT := ljT_exec`; the window order
`a2 ≤ b2a ≤ a3 ≤ b3a ≤ aB ≤ aP` and `1 ≤ a2` are derived from the named window positions and the step layout
(`LaterPos.lStps_len`, `bStps_len`). Premises added (none carrying a conclusion): exactly `ljSix_pos`'s without `hT`,
`hD`, `hM`, the readings `r2`, `hr2` of `ljT_exec`, and `ljEvJ`'s window facts; the key offset of the keyed traces
`offK` is kept separate from the forest's `off` (at J they coincide). No probability bound.

Witness (`nonVacuity`): the cover's disjunction holds through a side event when a link fails (`lcv_side`); failure
fixture `lcv_fail`: with every link true and the event false the disjunction fails, so the event-from-links step is
load-bearing.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterEvJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterTgtJ

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterCovJ

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JRunSoundClosure.RunFS (Wins)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSt
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinNest (RlE)
open ZK60.Lib.SegmentRun.JRunSoundClosure.ForestJ (ItF forestJ)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin (toTFK)
open ZK60.Lib.SegmentRun.JTowerSound.LaterKWin2 (IsLWinK2)
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights (rowBits)
open ZK60.Lib.SegmentRun.JTowerSound.LaterHw
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterExec (exRd)
open ZK60.Lib.SegmentRun.JTowerSound.LaterRd (lPre lStps rsL lt3Stps rsLB)
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2E
open ZK60.Lib.SegmentRun.JTowerSound.LaterFamJ (ljCsF cutRdD oRd)
open ZK60.Lib.SegmentRun.JTowerSound.BindEvJ (HdShape)
open ZK60.Lib.SegmentRun.JTowerSound.LaterPos (ljSix_pos lStps_len bStps_len)
open ZK60.Lib.SegmentRun.JTowerSound.LaterTgtJ (ljT_exec)
open ZK60.Lib.SegmentRun.JTowerSound.LaterEvJ (ljEvJ)
open ZK60.Circuit (GF gP)

/-! ## 1. The cover's logic -/

/-- **An event implied by six links holds, or one of the links fails.** -/
theorem cov6 {E L1 L2 L3 L4 L5 L6 : Prop} (h : L1 → L2 → L3 → L4 → L5 → L6 → E) :
    E ∨ ¬ L1 ∨ ¬ L2 ∨ ¬ L3 ∨ ¬ L4 ∨ ¬ L5 ∨ ¬ L6 := by
  by_cases h1 : L1
  · by_cases h2 : L2
    · by_cases h3 : L3
      · by_cases h4 : L4
        · by_cases h5 : L5
          · by_cases h6 : L6
            · exact Or.inl (h h1 h2 h3 h4 h5 h6)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inl h1)

/-! ## 2. The cover at J's later window -/

section Cov

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {μ ν Qc M₁ M₂ SxF Q : Type} [Fintype μ] [Fintype Qc]
variable (J : JFirst K μ ν Qc M₁ M₂ SxF Q) (a₃F : ℕ) (labF : List UInt8) (nttLog : ℕ) (s : Shp) (mw : ℕ)
  (tsOf : SxF × (Qc → K) → List WTerm)
variable (s2 s3 sB : Shp) (hn2 : 0 < s2.width) (hn3 : 0 < s3.width) (hnB : 0 < sB.width)
  (hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4) (hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4)
  (e2 e3 B2 B3 : ℕ) (Wf : UInt64 → ℕ) (a2 b2a a3 b3a : ℕ) (kk : Option Dig)
  (eB : ℕ) (hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4) (A eA aB aP : ℕ) (hasMsgB : ℕ → Bool)
  (labB : ℕ → List UInt8) (relB : List (TItem × Dig) → Prop) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
variable {L : ℕ} {γ : Type} (Adv : OC (QB L) Dig γ)
  (xVr : List (QB L × Dig) → Dig → (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (dVr : (Fin s2.rowVars → Bool) → Fin (2 ^ s2.codeLog) → K)
  (xur : List (QB L × Dig) → Dig → Fin (2 ^ s2.codeLog) → K) (dur : Fin (2 ^ s2.codeLog) → K)
  (xVn : List (QB L × Dig) → Dig → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (dVn : (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
  (xun : List (QB L × Dig) → Dig → Fin (2 ^ s3.codeLog) → K) (dun : Fin (2 ^ s3.codeLog) → K)
  (xDn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dDn : Fin (2 ^ sB.codeLog) → K)
  (xMn : List (QB L × Dig) → Dig → Fin (2 ^ sB.codeLog) → K) (dMn : Fin (2 ^ sB.codeLog) → K)
variable (R : List UInt8 → Bool) (Ks : Option Dig → Prop) [DecidablePred Ks] (off : Option Dig → UInt64)
  {ι : Type} (st : ι → QB L) (hinj : Function.Injective st) (hst : ∀ c, decodeLink (st c).2.1 = none)
  (hW : ∀ k, 0 < Wf k) (hW64 : ∀ k, Wf k ≤ 2 ^ 64)
variable (H : HIn → Dig) (tags : Role → MTag) (P : List (QB L × Dig))

/-- J's cut readers at the log `P` (`LaterFamJ.ljCsF`'s). -/
local notation "ℓVn" => cutRdD Adv xVn dVn P
local notation "ℓun" => cutRdD Adv xun dun P
local notation "ℓDn" => cutRdD Adv xDn dDn P
local notation "ℓVr" => oRd Adv xVr dVr P
local notation "ℓur" => oRd Adv xur dur P
local notation "ℓMn" => oRd Adv xMn dMn P
local notation "ℓW2" => ljW2 U hbij s2 hn2 hq2 e2 B2 Wf a2 b2a kk (w2X J a₃F labF a2)
local notation "ℓW3" => ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2)
local notation "ℓGY2" => ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk (w2X J a₃F labF a2) ℓVn
local notation "ℓWt2" => ljWt2 U s2 hn2 (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf)
local notation "ℓWt3" => LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk
  (w2X J a₃F labF a2) nttLog ℓVn (w2BIn U hbij J a₃F labF nttLog s s2 mw tsOf))
local notation "ℓDat" => w2Dat U ℓVr ℓur
set_option quotPrecheck false in
local notation "ℓND2" => (ℓW2).nextDat ℓGY2 ℓWt2 ℓDat ℓVn ℓun

variable {W α : Type} {kB : Option Dig} {domain : List UInt8} {hL : (startMsg domain).length ≤ L}
  {sk : List CSk} {εmax : ENNReal} {sHd : ℕ} {Wd : Wins W ι (ItF R Ks L) (QB L) Dig α} {hd : α → List (ItF R Ks L)}
  {w : W}

include hU in
/-- **THE COVER OF J'S LATER WINDOW** at the cut readers: on the executable's accepting first rung, W2, W3 and BASE
(named as in `ljSix_pos`, without BASE's target link) and the window facts, either the window's RunFS event holds (not
escaped at the head start, escaped at the end) or one of the six column links `hF2`, `hUu2`, `hF3`, `hUu3`, `hD`, `hM`
fails (the side events). -/
theorem ljCoverJ
    (hgeo2 : s2.codeLog ≤ nttLog ∧ s2.width + s2.pads + s2.maskWords + s2.pads ≤ s3.rows * s3.width)
    (hrows2 : s2.rows ≤ 2 ^ s2.rowVars) (hmw2 : s2.maskWords ≤ s2.width) (h642 : s2.width < 2 ^ 64)
    (hgeo3 : s3.codeLog ≤ nttLog ∧ s3.width + s3.pads + s3.maskWords + s3.pads ≤ sB.rows * sB.width)
    (hrows3 : s3.rows ≤ 2 ^ s3.rowVars) (hmw3 : s3.maskWords ≤ s3.width) (h643 : s3.width < 2 ^ 64)
    (hBr : sB.rows = 1)
    -- the first rung's executable values
    (hp : J.p = gP) (heF : HEq J.eF (Equiv.ofBijective (ZK60.Hiding.fp2 (F := GF) U) hbij))
    (hm2 : J.m2 = idxCnt J.t J.t) (ht0 : 0 < J.t)
    (T : Tr) (rounds : List (Fp2 × Fp2)) (hkr : rounds.length = J.kr) (eps : Fp2) (t1 : Tr)
    (heps : T.challengeFp2 H = (eps, t1)) (x0 : Fp2) (point : List Fp2) (ptarget : Fp2) (t2 : Tr) (c' : List Fp2)
    (hfr : foldRounds H rounds [] x0 t1 [] = some (point, ptarget, t2, c'))
    (tw : Tr) (pos : List ℕ) (t3 : Tr) (hpos : tw.challengeIndices H J.t (2 ^ J.h) = some (pos, t3))
    (t5 : Tr) (label : List UInt8) (gens : List (ℕ × Fp2 × Fp2)) (hgf : gens.map Prod.fst = pos) (z : Bool)
    (sc tg : Fp2) (ps : List (ℕ × Fp2 × Fp2)) (t' : Tr) (hbt : draws H t5 label ptarget gens z = some (sc, tg, ps, t'))
    (w0 : List Fp2) (hgw : generatorWeights nttLog s mw s2 ps = some w0)
    (hm : s.width + s.pads + (1 + 2 * point.length) ≤ s2.rows * s2.width)
    (xθ : SxF × (Qc → K)) (ts : List WTerm) (hts : tsOf xθ = ts) (m0 w2 mb : List UInt8)
    -- W2's accepting replay
    (T2 : Trans) (w2Root : Dig) (b2 : Batch) (p2 : LaterP) (b3 : Batch) (hs2 : T2.src = s2) (hx2 : T2.nxt = s3)
    (hc2 : 0 < s2.checks) (hR2 : replay H tags nttLog T2 w2Root b2 p2 = some b3)
    (point2 : List Fp2) (ptarget2 : Fp2) (t22 : Tr) (coeff2 : List Fp2) (pos2 : List ℕ) (t32 : Tr)
    (gens2 : List (ℕ × Fp2 × Fp2))
    (hf2 : foldRounds H p2.fold.rounds [] (p2.fold.maskSum.add ((challengeFp2Of ((laterT0 H T2 w2Root b2 p2).squeeze
      H).1).mul b2.target)) ((laterT0 H T2 w2Root b2 p2).squeeze H).2 (padded T2.src b2.weights)
        = some (point2, ptarget2, t22, coeff2))
    (hpos2 : (t22.absorb H (ascii "b6b-later-bind-next-before-old-positions") p2.nextRoot.toList).challengeIndices
      H T2.src.checks T2.src.domain = some (pos2, t32))
    (hg2 : laterCols H tags T2 w2Root point2 pos2 p2.cols = some gens2)
    -- W3's accepting replay
    (T3 : Trans) (root3 : Dig) (p3 : LaterP) (bB : Batch) (hs3 : T3.src = s3) (hx3' : T3.nxt = sB)
    (hc3 : 0 < s3.checks) (hR3 : replay H tags nttLog T3 root3 b3 p3 = some bB)
    (point3 : List Fp2) (ptarget3 : Fp2) (t23 : Tr) (coeff3 : List Fp2) (pos3 : List ℕ) (t33 : Tr)
    (gens3 : List (ℕ × Fp2 × Fp2))
    (hf3 : foldRounds H p3.fold.rounds [] (p3.fold.maskSum.add ((challengeFp2Of ((laterT0 H T3 root3 b3 p3).squeeze
      H).1).mul b3.target)) ((laterT0 H T3 root3 b3 p3).squeeze H).2 (padded T3.src b3.weights)
        = some (point3, ptarget3, t23, coeff3))
    (hpos3 : (t23.absorb H (ascii "b6b-later-bind-next-before-old-positions") p3.nextRoot.toList).challengeIndices
      H T3.src.checks T3.src.domain = some (pos3, t33))
    (hg3 : laterCols H tags T3 root3 point3 pos3 p3.cols = some gens3)
    -- BASE's accepting run
    (rootB : Dig) (pB : BaseP) (tB : Tr) (hvB : verifyBase H tags sB rootB bB pB = some tB) (hcB : 0 < sB.checks)
    -- the chain (keyed traces at the key offset `offK`)
    (offK : Option Dig → UInt64) (pre ZZ K2 K3 KB τ : List (TItem × Dig))
    (hK2 : K2 = (opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2
      gens2 (1 + 2 * T2.src.checks)))).map (keyE kk offK))
    (hK3 : K3 = (opTrace H b3.tr (Link.stpsOps (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3
      gens3 (1 + 2 * T3.src.checks)))).map (keyE kk offK))
    (hKB : KB = (opTrace H bB.tr (Link.stpsOps (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))).map
      (keyE kk offK))
    (hτR : τ = pre ++ (K2 ++ (K3 ++ (KB ++ ZZ))))
    (hpre : tRem Wf pre = some 0)
    (hok2 : Link.StpOK (fun c => Wf (c + offK kk)) b2.tr.counter
      (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks) ptarget2 gens2 (1 + 2 * T2.src.checks)))
    (hok3 : Link.StpOK (fun c => Wf (c + offK kk)) b3.tr.counter
      (lStps T3 root3 b3 p3 (idxCnt T3.src.checks T3.src.checks) ptarget3 gens3 (1 + 2 * T3.src.checks)))
    (hokB : Link.StpOK (fun c => Wf (c + offK kk)) bB.tr.counter
      (LaterBaseRd.bStps sB rootB bB pB (idxCnt sB.checks sB.checks)))
    -- the windows
    (ha2 : a2 = pre.length + 4)
    (hb2 : b2a = pre.length + 4 + (Link.stpsOps (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)))).length
      + (lt3Stps ptarget2 gens2).length)
    (ha3 : a3 = (pre ++ K2).length + 4)
    (hb3 : b3a = (pre ++ K2).length + 4 + (Link.stpsOps (rdStps (rsL p3 (idxCnt T3.src.checks
      T3.src.checks)))).length + (lt3Stps ptarget3 gens3).length)
    (haB : aB = (pre ++ K2 ++ K3).length + 3) (haP : aP = (pre ++ K2 ++ K3).length + 6)
    -- the first rung's reading links
    (ha2F : J.a₂ ≤ pre.length + 4)
    (hrd : (fL J a₃F labF).readAll (τ.take (pre.length + 4)) = some (hdRd m0 (T.squeeze H).1 rounds
      (foldDigs H rounds t1) w2 (Link.sqDs H tw J.m2)
        ++ [(mb, Link.sqDs H (t5.absorb H label (ascii "scalar,ordered-source-and-u")) (1 + 2 * gens.length))]))
    (hcx : J.childX (τ.take J.a₂) = some xθ)
    -- W2's batch, not good at the cut reader at W2's root
    (hr : b2.rows = s2.rows) (hwd : b2.width = s2.width) (hwb : b2.weights = firstW s w0 ts sc eps point)
    (hng : ¬ BatchGood U (encLin (ptsK s2.codeLog) (coefForm hn2)) e2 (rowBits s2.rowVars)
      (ljCol s2.width s2.pads hn2) b2 (ℓVr (some w2Root.toList)))
    -- BASE's labels; the readings
    (hM0 : hasMsgB 0 = true) (hl0 : labB 0 = keyBytes kk ++ ascii "b6b-base-targets") (hmP0 : hmP 0 = true)
    (hlP : labP 0 = keyBytes kk ++ ascii "b6b-base-masked-pads")
    (r2 : List (List UInt8 × List Dig))
    (hr2 : r2 = exRd H T2 w2Root b2 p2 t22 t32 ptarget2 gens2 (fpB [p2.fold.maskSum]) p2.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    (x3 : Option (SxW K SxF Qc × List (List UInt8 × List Dig))) (r3 : List (List UInt8 × List Dig))
    (hx3 : x3 = some (w2X J a₃F labF a2 (τ.take a2), r2))
    (hr3 : r3 = exRd H T3 root3 b3 p3 t23 t33 ptarget3 gens3 (fpB [p3.fold.maskSum]) p3.nextRoot.toList
      (ascii "scalar,ordered-source-and-u"))
    -- the window on the forest (`ljEvJ`'s facts)
    (hwin : IsLWinK2 R Ks st kB domain hL off Wf (fun P' => ljCsF U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3
        hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur
        xVn dVn xun dun xDn dDn xMn dMn P') sk εmax sHd (a2 - 1) Wd hd w)
    (hsh : HdShape hd (stepsF R Ks L off Wf hW hW64) sHd (a2 - 1)) (G : QB L → Dig) (a : α)
    (hτC : (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
      ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).map (toTE (toTFK R Ks L off)) = τ)
    (hgd : ∃ τ1 : List (ItB L × Dig), List.Forall₂ (RlE (RlF R Ks L kB)) τ1
      ((((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)).take (a2 - 1))) :
    (¬ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        (((Wd.heads w a).take (Wd.s w)).flatMap (stepsF R Ks L off Wf hW hW64).items))
      ∧ Wd.St w P (((forestJ R Ks L st hinj hst).toEnc (Wd.root w)).chainFrom G []
        ((Wd.heads w a).flatMap (stepsF R Ks L off Wf hW hW64).items)))
    -- hF2: W2's extracted table at W2's drawn positions is the opened columns' folded value
    ∨ ¬ (∀ q : Fin (ℓW2).t,
      ((ℓW2).lG ℓWt2 (w2X J a₃F labF a2 (τ.take a2))).folded (((ℓW2).rd ℓGY2).rho ((ℓW2).ldr r2))
        (ℓDat (w2X J a₃F labF a2 (τ.take a2))).V (((ℓW2).rd ℓGY2).pos ((ℓW2).ldr r2) q)
        = (gens2.getD q gd0).2.1.toK U)
    -- hUu2: W2's extracted U row at those positions is the opened columns' U value
    ∨ ¬ (∀ q : Fin (ℓW2).t,
      (ℓDat (w2X J a₃F labF a2 (τ.take a2))).u (((ℓW2).rd ℓGY2).pos ((ℓW2).ldr r2) q)
        = (gens2.getD q gd0).2.2.toK U)
    -- hF3: W3's likewise (its table is W2's next data)
    ∨ ¬ (∀ q : Fin (ℓW3).t,
      ((ℓW3).lG ℓWt3 x3).folded (((ℓW3).rd (ljGY3 sB hnB eB ℓDn)).rho ((ℓW3).ldr r3))
        (ℓND2 x3).V (((ℓW3).rd (ljGY3 sB hnB eB ℓDn)).pos ((ℓW3).ldr r3) q)
        = (gens3.getD q gd0).2.1.toK U)
    -- hUu3
    ∨ ¬ (∀ q : Fin (ℓW3).t,
      (ℓND2 x3).u (((ℓW3).rd (ljGY3 sB hnB eB ℓDn)).pos ((ℓW3).ldr r3) q) = (gens3.getD q gd0).2.2.toK U)
    -- hD: BASE's extracted data row at BASE's positions is the opened column's `d`
    ∨ ¬ (∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      ℓDn ((ℓW3).msgY r3)
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.d.toK U)
    -- hM: BASE's extracted mask row at BASE's mask root is the opened column's `m`
    ∨ ¬ (∀ (q : Fin sB.checks) (c : BaseCol), pB.cols[(q : ℕ)]? = some c →
      ℓMn (Block.absAt (LaterBaseRd.bHd H (pre ++ K2 ++ K3) kk offK sB rootB bB pB) (aB - 1))
        ((LaterBaseX.bRdC U hbij sB (idxCnt sB.checks sB.checks) hqB sB.width sB.pads).posB
          (dRd id (LaterBaseX.bRd H sB rootB bB pB (idxCnt sB.checks sB.checks))) q) = c.m.toK U) := by
  refine cov6 (fun hF2 hUu2 hF3 hUu3 hD hM => ?_)
  -- the window order from the positions and the step layout
  have hK2l : K2.length = 4 + (Link.stpsOps (rdStps (rsL p2 (idxCnt T2.src.checks T2.src.checks)))).length
      + (lt3Stps ptarget2 gens2).length + (Link.stpsOps (rdStps (rsLB (1 + 2 * T2.src.checks)))).length := by
    rw [hK2, List.length_map, Block.opTrace_length, lStps_len]
  have hK3l : K3.length = 4 + (Link.stpsOps (rdStps (rsL p3 (idxCnt T3.src.checks T3.src.checks)))).length
      + (lt3Stps ptarget3 gens3).length + (Link.stpsOps (rdStps (rsLB (1 + 2 * T3.src.checks)))).length := by
    rw [hK3, List.length_map, Block.opTrace_length, lStps_len]
  have ha3' := ha3
  have hb3' := hb3
  have haB' := haB
  have haP' := haP
  simp only [List.length_append] at ha3' hb3' haB' haP'
  have h0 : a2 ≤ b2a := by omega
  have h1 : b2a ≤ a3 := by omega
  have h2 : a3 ≤ b3a := by omega
  have h3 : b3a ≤ aB := by omega
  have h4 : aB ≤ aP := by omega
  have ha2' : 1 ≤ a2 := by omega
  -- BASE's target link from the column links
  have hτ2 : τ = pre ++ ((opTrace H b2.tr (Link.stpsOps (lStps T2 w2Root b2 p2 (idxCnt T2.src.checks T2.src.checks)
      ptarget2 gens2 (1 + 2 * T2.src.checks)))).map (keyE kk offK) ++ (K3 ++ (KB ++ ZZ))) := by
    rw [hτR, hK2]
  have hT := ljT_exec (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog)
    (s := s) (mw := mw) (tsOf := tsOf) (s2 := s2) (s3 := s3) (sB := sB) (hn2 := hn2) (hn3 := hn3) (hnB := hnB)
    (hq2 := hq2) (hq3 := hq3) (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (W := Wf) (a2 := a2) (b2a := b2a)
    (a3 := a3) (b3a := b3a) (kk := kk) (Vr := ℓVr) (ur := ℓur) (Vn := ℓVn) (eB := eB) (Dn := ℓDn) (un := ℓun)
    (H := H) (tags := tags) (T2 := T2) (w2Root := w2Root) (b2 := b2) (p2 := p2) (b3 := b3) (hs2 := hs2) (hc2 := hc2)
    (hR2 := hR2) (point2 := point2) (ptarget2 := ptarget2) (t22 := t22) (coeff2 := coeff2) (pos2 := pos2)
    (t32 := t32) (gens2 := gens2) (hf2 := hf2) (hpos2 := hpos2) (hg2 := hg2) (T3 := T3) (root3 := root3) (p3 := p3)
    (bB := bB) (hs3 := hs3) (hc3 := hc3) (hR3 := hR3) (point3 := point3) (ptarget3 := ptarget3) (t23 := t23)
    (coeff3 := coeff3) (pos3 := pos3) (t33 := t33) (gens3 := gens3) (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3)
    (off := offK) (pre := pre) (ZZ := K3 ++ (KB ++ ZZ)) (τ := τ) (hτ := hτ2) (ha2 := ha2) (r2 := r2) (hr2 := hr2)
    (x3 := x3) (r3 := r3) (hx3 := hx3) (hr3 := hr3) (hF2 := hF2) (hUu2 := hUu2) (hF3 := hF3) (hUu3 := hUu3)
  -- the keyed escape at the cut readers
  have hE := ljSix_pos (U := U) (hU := hU) (hbij := hbij) (J := J) (a₃F := a₃F) (labF := labF) (nttLog := nttLog)
    (s := s) (mw := mw) (tsOf := tsOf) (s2 := s2) (s3 := s3) (sB := sB) (hn2 := hn2) (hn3 := hn3) (hnB := hnB)
    (hq2 := hq2) (hq3 := hq3) (e2 := e2) (e3 := e3) (B2 := B2) (B3 := B3) (W := Wf) (a2 := a2) (b2a := b2a)
    (a3 := a3) (b3a := b3a) (kk := kk) (Vr := ℓVr) (ur := ℓur) (Vn := ℓVn) (eB := eB) (Dn := ℓDn) (hqB := hqB)
    (un := ℓun) (Mn := ℓMn) (A := A) (eA := eA) (aB := aB) (aP := aP) (hasMsgB := hasMsgB) (labB := labB)
    (zOf := fun hdr => Block.absAt hdr (aB - 1)) (relB := relB) (hmP := hmP) (labP := labP) (H := H) (tags := tags)
    (hgeo2 := hgeo2) (hrows2 := hrows2) (hmw2 := hmw2) (h642 := h642) (hgeo3 := hgeo3) (hrows3 := hrows3)
    (hmw3 := hmw3) (h643 := h643) (hBr := hBr) (hp := hp) (heF := heF) (hm2 := hm2) (ht0 := ht0) (T := T)
    (rounds := rounds) (hkr := hkr) (eps := eps) (t1 := t1) (heps := heps) (x0 := x0) (point := point)
    (ptarget := ptarget) (t2 := t2) (c' := c') (hfr := hfr) (tw := tw) (pos := pos) (t3 := t3) (hpos := hpos)
    (t5 := t5) (label := label) (gens := gens) (hgf := hgf) (z := z) (sc := sc) (tg := tg) (ps := ps) (t' := t')
    (hbt := hbt) (w := w0) (hgw := hgw) (hm := hm) (xθ := xθ) (ts := ts) (hts := hts) (m0 := m0) (w2 := w2)
    (mb := mb) (T2 := T2) (w2Root := w2Root) (b2 := b2) (p2 := p2) (b3 := b3) (hs2 := hs2) (hx2 := hx2)
    (hc2 := hc2) (hR2 := hR2) (point2 := point2) (ptarget2 := ptarget2) (t22 := t22) (coeff2 := coeff2)
    (pos2 := pos2) (t32 := t32) (gens2 := gens2) (hf2 := hf2) (hpos2 := hpos2) (hg2 := hg2) (T3 := T3)
    (root3 := root3) (p3 := p3) (bB := bB) (hs3 := hs3) (hx3' := hx3') (hc3 := hc3) (hR3 := hR3)
    (point3 := point3) (ptarget3 := ptarget3) (t23 := t23) (coeff3 := coeff3) (pos3 := pos3) (t33 := t33)
    (gens3 := gens3) (hf3 := hf3) (hpos3 := hpos3) (hg3 := hg3) (rootB := rootB) (pB := pB) (tB := tB)
    (hacc := hvB) (hcB := hcB) (off := offK) (pre := pre) (ZZ := ZZ) (K2 := K2) (K3 := K3) (KB := KB) (τ := τ)
    (hK2 := hK2) (hK3 := hK3) (hKB := hKB) (hτ := hτR) (hpre := hpre) (hok2 := hok2) (hok3 := hok3)
    (hokB := hokB) (ha2 := ha2) (hb2 := hb2) (ha3 := ha3) (hb3 := hb3) (haB := haB) (haP := haP) (ha2F := ha2F)
    (hrd := hrd) (hcx := hcx) (hr := hr) (hw := hwd) (hwb := hwb) (hng := hng) (hM0 := hM0) (hl0 := hl0)
    (hmP0 := hmP0) (hlP := hlP) (x3 := x3) (r3 := r3) (hx3 := by rw [hx3, hr2]) (hr3 := hr3) (hT := hT)
    (hD := hD) (hM := hM)
  exact ljEvJ U hbij J a₃F labF nttLog s mw tsOf s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 Wf a2 b2a a3 b3a kk eB hqB
    A eA aB aP hasMsgB labB relB hmP labP Adv xVr dVr xur dur xVn dVn xun dun xDn dDn xMn dMn R Ks off st hinj hst hW
    hW64 h0 h1 h2 h3 h4 ha2' hwin hsh P G a τ hτC hgd hE

end Cov

/-! ## Fixtures -/

/-- **A side event covers**: with the event false and the first link false, the cover's disjunction holds. -/
theorem lcv_side : False ∨ ¬ False ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True :=
  Or.inr (Or.inl not_false)

/-- **Failure fixture**: with every link true and the event false the disjunction fails, so the cover's event case
(the event from the six links) is load-bearing. -/
theorem lcv_fail : ¬ (False ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True) := by
  intro h
  rcases h with h | h | h | h | h | h | h <;> first | exact h | exact h trivial

/-- The component's non-vacuity (gate convention): the cover's disjunction through a side event (`lcv_side`); failure
fixture `lcv_fail` (all links true, event false: the disjunction fails). No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ¬ (False ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True)
  honestAccepts _ := False ∨ ¬ False ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True ∨ ¬ True

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lcv_fail, lcv_side⟩

end ZK60.Lib.SegmentRun.JTowerSound.LaterCovJ

/-
D102 step 7, lane J7 later rungs (bridge B7; D63, profile J `w16b6j-dev-v1`), piece L30a: **the six members of J's
later-rungs schedule agree under the guarded member relation**, given only that their log readers agree on the
values the members read.

`LaterCut.lf_fam2` turns `hfam` (RunFS's step-family stability at the two-start window) into one fact per member:
`LaterCut.LMemEq2` at every reading of the step family. Each member reads the prover's log only through named readers
(W2's data `dat`, W3's table and U row `Vn`, `un`, BASE's data row `Dn`, the mask row `Mn`), each at ONE value:
* W2's head and BAT tail: `dat` at W2's statement (`xOf` of the header) and the W-message decoder at round `k + 1`'s
  message (`lm_head`, `lm_bat`, through `lm_lsubSt`);
* W3's head and BAT tail: W3's data is W2's `nextDat` at W2's complete reading (`lm_nextDat`: `Vn`, `un` at W2's
  round-`k + 1` message, the model's next target at W2's data, `lm_nextT`), W3's decoder at W3's round-`k + 1` message;
* BASE's two windows: BASE's claim, its data row `Dn` at W3's round-`k + 1` message and its target (`lm_baseDat_dT`),
  the mask row `Mn` ONLY after BASE has read a round (`lm_baseDat_m`; `lm_baseSt`, `lm_baseHd`, `lm_baseTl`).
The claim weights of W3 and BASE's claim read W2's and W3's outgoing batches, which do not depend on the decoders
(`LaterW2X.outB_gY`): `ljWt3_V`, `ljBIn3_V`, `ljClaimB_V`.

**`ljSix_mem`**: at J's instance (`LaterSixJ.ljSixCs`), for any family of readings `Fam` closed under `take` and any
two reader sets, the members pairwise `LMemEq2` at every reading of `Fam`, given: `hdat` (W2's data agrees at the
statement of every `Fam` reading), `hVn` (`Vn`, `un` agree at the round-`k + 1` message of every W2 head reading),
`hDn` (`Dn` likewise for W3), `hMn` (`Mn` agrees at `zOf` of every `Fam` reading once BASE has read its round-0
message somewhere in `Fam`) and `hM0` (BASE's round 0 has a message: `ljSix_pos`'s `hM0`). No premise carries a
conclusion: each is an equality of two readers at one value. `LaterFamJ` discharges them for the cut readers.

Witness (`nonVacuity`): the BAT tail's state reads round `k + 1` inside the head's `k + 2` rounds (`lm_bat`'s length
premise), at `k = 0`: `([e₀, e₁] ++ ρ)[1]? = some e₁`; failure fixture `lm_shortFail`: with only `k + 1` head rounds
the same index reads the tail's own round, so the length premise is needed. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterW2X
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterCut

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.LaterMem

open ZK60.Sound
open ZK60.Exec
open ZK60.B6b
open ZK60.B6b.TowerExec
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWin
open ZK60.Lib.SegmentRun.JTowerSound.LaterSix (sixCs)
open ZK60.Lib.SegmentRun.JTowerSound.LaterSixJ
open ZK60.Lib.SegmentRun.JTowerSound.LaterW2X (outB_gY)
open ZK60.Lib.SegmentRun.JTowerSound.LaterFam (lf_rungCSub_St lf_rungSt_congr lf_lbaseCSub_St lf_lbaseSt_congr
  lf_tail_congr lf_tailE_congr)
open ZK60.Lib.SegmentRun.JTowerSound.LaterCut (LMemEq2 lMemEq2_of_St)
open ZK60.Circuit (GF gP)

/-! ## 1. A later rung's members -/

section Rung

variable {F μ ν M Sx : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype μ] {L : LRungP F μ ν M Sx}
  {gY gY₁ : M → ν → F} {Wt Wt₁ : Sx → (Fin L.k → Bool) → μ → F}
  {dat dat₁ : Sx → RungData F (Fin (2 ^ L.h)) (Fin L.k → Bool)}

/-- **A later rung's state reads its claim, its data at the statement and the decoder at round `k + 1`'s message.** -/
theorem lm_lsubSt (hdr : List (TItem × Dig)) (ptr : List (List UInt8 × List Dig))
    (hG : L.lG Wt (L.xOf hdr) = L.lG Wt₁ (L.xOf hdr)) (hd : dat (L.xOf hdr) = dat₁ (L.xOf hdr))
    (hy : ∀ m ds', ptr[L.k + 1]? = some (m, ds') → gY (L.dec m) = gY₁ (L.dec m)) :
    (L.lsub gY Wt dat).St hdr ptr ↔ (L.lsub gY₁ Wt₁ dat₁).St hdr ptr := by
  rw [LRungP.lsub, LRungP.lsub, lf_rungCSub_St, lf_rungCSub_St]
  refine lf_rungSt_congr _ gY gY₁ (L.lG Wt) (L.lG Wt₁) dat dat₁ (L.xOf hdr) _ hG hd ?_
  show (((ptr.map (fun q => (L.dec q.1, q.2.map halves)))[L.k + 1]?).map (fun e => gY e.1)).getD 0
    = (((ptr.map (fun q => (L.dec q.1, q.2.map halves)))[L.k + 1]?).map (fun e => gY₁ e.1)).getD 0
  rw [List.getElem?_map]
  rcases h : ptr[L.k + 1]? with _ | ⟨m, ds'⟩
  · rfl
  · exact hy m ds' h

/-- **W2's / W3's head**: the members agree at `Lr` when the claim and data agree at the statement and the decoders
at round `k + 1`'s message of the head's reading. -/
theorem lm_head (W : UInt64 → ℕ) (Lr : List (TItem × Dig))
    (hG : L.lG Wt (L.xOf (Lr.take L.a)) = L.lG Wt₁ (L.xOf (Lr.take L.a)))
    (hd : dat (L.xOf (Lr.take L.a)) = dat₁ (L.xOf (Lr.take L.a)))
    (hy : ∀ ptr pm ds m ds', cRd L.RH W (Lr.drop L.a) = some (ptr, pm, ds) → ptr[L.k + 1]? = some (m, ds') →
      gY (L.dec m) = gY₁ (L.dec m)) :
    LMemEq2 W Lr (L.head gY Wt dat) (L.head gY₁ Wt₁ dat₁) := by
  refine lMemEq2_of_St W Lr _ _ rfl rfl (fun _ ptr hptr => ?_)
  refine lm_lsubSt (Lr.take L.a) ptr hG hd (fun m ds' hm => ?_)
  rcases hptr with rfl | ⟨pm, ds, hc⟩
  · simp at hm
  · exact hy ptr pm ds m ds' hc hm

/-- **W2's / W3's BAT tail**: as the head, at the head's complete reading inside the tail's header. -/
theorem lm_bat (W : UInt64 → ℕ) (Lr : List (TItem × Dig))
    (hG : L.lG Wt (L.xOf ((Lr.take L.a₃).take L.a)) = L.lG Wt₁ (L.xOf ((Lr.take L.a₃).take L.a)))
    (hd : dat (L.xOf ((Lr.take L.a₃).take L.a)) = dat₁ (L.xOf ((Lr.take L.a₃).take L.a)))
    (hy : ∀ ptr pm ds m ds', cRd L.RH L.W ((Lr.take L.a₃).drop L.a) = some (ptr, pm, ds) →
      ptr.length = L.k + 2 → ptr[L.k + 1]? = some (m, ds') → gY (L.dec m) = gY₁ (L.dec m)) :
    LMemEq2 W Lr (L.bat gY Wt dat) (L.bat gY₁ Wt₁ dat₁) := by
  refine lMemEq2_of_St W Lr _ _ rfl rfl (fun _ ρ _ => ?_)
  refine lf_tail_congr L.W (L.lsub gY Wt dat) (L.lsub gY₁ Wt₁ dat₁) (L.k + 2) L.a₃ (fun _ => true)
    (fun _ => L.labB) rfl rfl (Lr.take L.a₃) ρ (fun ptr pm ds hc hl => ?_)
  refine lm_lsubSt _ _ hG hd (fun m ds' hm => ?_)
  have hlt : L.k + 1 < ptr.length := by omega
  rw [List.getElem?_append_left hlt] at hm
  exact hy ptr pm ds m ds' hc hl hm

/-- **The model's next target reads the rung's data at the statement only** (not the decoder). -/
theorem lm_nextT (x : Sx) (r : List (List UInt8 × List Dig)) (hd : dat x = dat₁ x) :
    L.nextT gY Wt dat x r = L.nextT gY₁ Wt dat₁ x r := by
  unfold LRungP.nextT
  rw [hd]
  rfl

/-- The message `msgY` names on a complete reading is round `k + 1`'s of its head part. -/
theorem lm_getD (ptr ρ : List (List UInt8 × List Dig)) (hlt : L.k + 1 < ptr.length) :
    (ptr ++ ρ).getD (L.k + 1) ([], []) = ptr[L.k + 1] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- **The next rung's data at a header reads `Vn`, `un` at the head's round-`k + 1` message and the rung's data at its
statement.** -/
theorem lm_nextDat {h' k' : ℕ} {Vn Vn₁ : M → (Fin k' → Bool) → Fin (2 ^ h') → F} {un un₁ : M → Fin (2 ^ h') → F}
    (X : List (TItem × Dig)) (hd : dat (L.xOf (X.take L.a)) = dat₁ (L.xOf (X.take L.a)))
    (hV : ∀ ptr pm ds m ds', cRd L.RH L.W ((X.take L.a₃).drop L.a) = some (ptr, pm, ds) →
      ptr[L.k + 1]? = some (m, ds') → Vn (L.dec m) = Vn₁ (L.dec m) ∧ un (L.dec m) = un₁ (L.dec m)) :
    L.nextDat gY Wt dat Vn un (L.nextX X) = L.nextDat gY₁ Wt dat₁ Vn₁ un₁ (L.nextX X) := by
  unfold LRungP.nextX
  rcases h : L.readAll X with _ | r
  · rfl
  · obtain ⟨-, -, ptr, ρ, rfl, hp, -⟩ := L.readAll_some h
    obtain ⟨pm, ds, hc, hpl⟩ := (rdDone_eq_some _ _ _).mp hp
    have hlt : L.k + 1 < ptr.length := by omega
    obtain ⟨h1, h2⟩ := hV ptr pm ds (ptr[L.k + 1]).1 (ptr[L.k + 1]).2 hc (by rw [List.getElem?_eq_getElem hlt])
    show (⟨Vn (L.msgY (ptr ++ ρ)), un (L.msgY (ptr ++ ρ)), L.nextT gY Wt dat (L.xOf (X.take L.a)) (ptr ++ ρ)⟩ :
        RungData F (Fin (2 ^ h')) (Fin k' → Bool))
      = ⟨Vn₁ (L.msgY (ptr ++ ρ)), un₁ (L.msgY (ptr ++ ρ)), L.nextT gY₁ Wt dat₁ (L.xOf (X.take L.a)) (ptr ++ ρ)⟩
    unfold LRungP.msgY
    rw [lm_getD ptr ρ hlt, h1, h2, lm_nextT (gY₁ := gY₁) _ _ hd]

variable {ιB Z : Type} {Dn Dn₁ : M → ιB → F} {Mn Mn₁ : Z → ιB → F}

/-- **BASE's data row and target at a header read `Dn` at the rung's round-`k + 1` message and the rung's data at
its statement** (not the mask row). -/
theorem lm_baseDat_dT (X : List (TItem × Dig)) (z : Z)
    (hd : dat (L.xOf (X.take L.a)) = dat₁ (L.xOf (X.take L.a)))
    (hD : ∀ ptr pm ds m ds', cRd L.RH L.W ((X.take L.a₃).drop L.a) = some (ptr, pm, ds) →
      ptr[L.k + 1]? = some (m, ds') → Dn (L.dec m) = Dn₁ (L.dec m)) :
    (L.baseDat gY Wt dat Dn Mn (L.nextX X, z)).d₀ = (L.baseDat gY₁ Wt dat₁ Dn₁ Mn₁ (L.nextX X, z)).d₀
      ∧ (L.baseDat gY Wt dat Dn Mn (L.nextX X, z)).T = (L.baseDat gY₁ Wt dat₁ Dn₁ Mn₁ (L.nextX X, z)).T := by
  unfold LRungP.nextX
  rcases h : L.readAll X with _ | r
  · exact ⟨rfl, rfl⟩
  · obtain ⟨-, -, ptr, ρ, rfl, hp, -⟩ := L.readAll_some h
    obtain ⟨pm, ds, hc, hpl⟩ := (rdDone_eq_some _ _ _).mp hp
    have hlt : L.k + 1 < ptr.length := by omega
    have h1 := hD ptr pm ds (ptr[L.k + 1]).1 (ptr[L.k + 1]).2 hc (by rw [List.getElem?_eq_getElem hlt])
    refine ⟨?_, ?_⟩
    · show Dn (L.msgY (ptr ++ ρ)) = Dn₁ (L.msgY (ptr ++ ρ))
      unfold LRungP.msgY
      rw [lm_getD ptr ρ hlt]
      exact h1
    · show L.nextT gY Wt dat (L.xOf (X.take L.a)) (ptr ++ ρ) = L.nextT gY₁ Wt dat₁ (L.xOf (X.take L.a)) (ptr ++ ρ)
      exact lm_nextT _ _ hd

/-- **BASE's mask row is `Mn` at the extra header reading** (zero without a statement). -/
theorem lm_baseDat_m {o : Option (Sx × List (List UInt8 × List Dig))} {z : Z} (hM : Mn z = Mn₁ z) :
    (L.baseDat gY Wt dat Dn Mn (o, z)).m = (L.baseDat gY₁ Wt dat₁ Dn₁ Mn₁ (o, z)).m := by
  rcases o with _ | ⟨x, r⟩
  · rfl
  · exact hM

end Rung

/-! ## 2. BASE's members -/

section Base

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {μ M Sx : Type} [Fintype μ]
  {p : ℕ} {eF : ZMod p × ZMod p ≃ F} {h t m2 : ℕ} {hnQ : t ≤ m2 * 4} {gMt : M → F} {gR : M → μ → F}
  {H H₁ : Sx → BaseRung F (Fin (2 ^ h)) μ} {dat dat₁ : Sx → LBaseData F (Fin (2 ^ h))} {A e a : ℕ}
  {hasMsg : ℕ → Bool} {lab : ℕ → List UInt8} {xOf : List (TItem × Dig) → Sx} {dec : List UInt8 → M}
  {rel : List (TItem × Dig) → Prop}

/-- **BASE's state reads its claim, its data row and target at the statement, and the mask row only after a round.** -/
theorem lm_baseSt (hdr : List (TItem × Dig)) (ptr : List (List UInt8 × List Dig))
    (hH : H (xOf hdr) = H₁ (xOf hdr)) (hd0 : (dat (xOf hdr)).d₀ = (dat₁ (xOf hdr)).d₀)
    (hT : (dat (xOf hdr)).T = (dat₁ (xOf hdr)).T) (hm : ptr ≠ [] → (dat (xOf hdr)).m = (dat₁ (xOf hdr)).m) :
    (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel).St hdr ptr
      ↔ (lbaseCSub p eF h t m2 hnQ gMt gR H₁ dat₁ A e a hasMsg lab xOf dec rel).St hdr ptr := by
  rw [lf_lbaseCSub_St, lf_lbaseCSub_St]
  exact lf_lbaseSt_congr _ H H₁ dat dat₁ (xOf hdr) _ hH hd0 hT (fun hne => hm (fun h0 => hne (by rw [h0]; rfl)))

/-- **BASE's `λ` window** (`headSub .. 1`): the mask row is asked only when BASE has read its round. -/
theorem lm_baseHd (W : UInt64 → ℕ) (Lr : List (TItem × Dig))
    (hH : H (xOf (Lr.take a)) = H₁ (xOf (Lr.take a)))
    (hd0 : (dat (xOf (Lr.take a))).d₀ = (dat₁ (xOf (Lr.take a))).d₀)
    (hT : (dat (xOf (Lr.take a))).T = (dat₁ (xOf (Lr.take a))).T)
    (hm : ∀ ptr pm ds, cRd ⟨1, (lbaseRdCode p eF h t m2 hnQ gMt gR).wB, hasMsg, lab⟩ W (Lr.drop a)
      = some (ptr, pm, ds) → ptr ≠ [] → (dat (xOf (Lr.take a))).m = (dat₁ (xOf (Lr.take a))).m) :
    LMemEq2 W Lr (headSub (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel) 1)
      (headSub (lbaseCSub p eF h t m2 hnQ gMt gR H₁ dat₁ A e a hasMsg lab xOf dec rel) 1) := by
  refine lMemEq2_of_St W Lr _ _ rfl rfl (fun _ ptr hptr => ?_)
  refine lm_baseSt (H := H) (H₁ := H₁) (dat := dat) (dat₁ := dat₁) (A := A) (e := e) (a := a) (hasMsg := hasMsg) (lab := lab)
    (xOf := xOf) (dec := dec) (rel := rel) (Lr.take a) ptr hH hd0 hT (fun hne => ?_)
  rcases hptr with rfl | ⟨pm, ds, hc⟩
  · exact absurd rfl hne
  · exact hm ptr pm ds hc hne

/-- **BASE's positions window** (`tailSubE .. 1 aP ..`): BASE's state at its full reading; the round is read. -/
theorem lm_baseTl (W W' : UInt64 → ℕ) (aP : ℕ) (hmP : ℕ → Bool) (labP : ℕ → List UInt8)
    (ext : List (TItem × Dig) → List UInt8 → List UInt8) (Lr : List (TItem × Dig))
    (hH : H (xOf ((Lr.take aP).take a)) = H₁ (xOf ((Lr.take aP).take a)))
    (hd0 : (dat (xOf ((Lr.take aP).take a))).d₀ = (dat₁ (xOf ((Lr.take aP).take a))).d₀)
    (hT : (dat (xOf ((Lr.take aP).take a))).T = (dat₁ (xOf ((Lr.take aP).take a))).T)
    (hm : ∀ ptr pm ds, cRd ⟨1, (lbaseRdCode p eF h t m2 hnQ gMt gR).wB, hasMsg, lab⟩ W ((Lr.take aP).drop a)
      = some (ptr, pm, ds) → ptr.length = 1 →
        (dat (xOf ((Lr.take aP).take a))).m = (dat₁ (xOf ((Lr.take aP).take a))).m) :
    LMemEq2 W' Lr (tailSubE W (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel) 1 aP hmP labP ext)
      (tailSubE W (lbaseCSub p eF h t m2 hnQ gMt gR H₁ dat₁ A e a hasMsg lab xOf dec rel) 1 aP hmP labP ext) := by
  refine lMemEq2_of_St W' Lr _ _ rfl rfl (fun _ ρ _ => ?_)
  exact lf_tailE_congr W (lbaseCSub p eF h t m2 hnQ gMt gR H dat A e a hasMsg lab xOf dec rel)
    (lbaseCSub p eF h t m2 hnQ gMt gR H₁ dat₁ A e a hasMsg lab xOf dec rel) 1 aP hmP labP ext rfl rfl (Lr.take aP) ρ
    (fun ptr pm ds hc hl => lm_baseSt (H := H) (H₁ := H₁) (dat := dat) (dat₁ := dat₁) (A := A) (e := e) (a := a) (hasMsg := hasMsg) (lab := lab)
    (xOf := xOf) (dec := dec) (rel := rel) _ _ hH hd0 hT
      (fun _ => hm ptr pm ds hc hl))

end Base

/-! ## 3. J's instance -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] {U : K}
  {hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)}
variable {Sx : Type} {s2 s3 sB : Shp} {hn2 : 0 < s2.width} {hn3 : 0 < s3.width} {hnB : 0 < sB.width}
  {hq2 : s2.checks ≤ idxCnt s2.checks s2.checks * 4} {hq3 : s3.checks ≤ idxCnt s3.checks s3.checks * 4}
  {e2 e3 B2 B3 : ℕ} {W : UInt64 → ℕ} {a2 b2 a3 b3 : ℕ} {kk : Option Dig} {xOf : List (TItem × Dig) → Sx}
  {nttLog : ℕ} {bIn : Sx → Batch} {eB : ℕ}

/-- **W3's claim weights do not depend on `Vn`** (W2's outgoing batch does not read the decoder). -/
theorem ljWt3_V (Vn Vn' : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) :
    ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn
      = ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn := by
  funext xr
  unfold ljWt3
  rw [outB_gY U hbij _ _ (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn')]

/-- **W3's incoming batch does not depend on `Vn`.** -/
theorem ljBIn3_V (Vn Vn' : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K) :
    ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn
      = ljBIn3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn := by
  funext o
  rcases o with _ | ⟨x, r⟩
  · rfl
  · exact outB_gY U hbij _ _ _ nttLog s2 s3 _ _

/-- **BASE's claim does not depend on `Vn`, `Dn`.** -/
theorem ljClaimB_V (Vn Vn' : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn Dn' : List UInt8 → Fin (2 ^ sB.codeLog) → K) :
    ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn
      = ljClaimB U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn eB Dn' := by
  funext xr
  unfold ljClaimB
  rw [ljBIn3_V Vn Vn', outB_gY U hbij _ (ljGY3 sB hnB eB Dn) (ljGY3 sB hnB eB Dn')]

variable {Z : Type} {hqB : sB.checks ≤ idxCnt sB.checks sB.checks * 4} {A eA aB : ℕ} {hasMsgB : ℕ → Bool}
  {labB : ℕ → List UInt8} {zOf : List (TItem × Dig) → Z} {relB : List (TItem × Dig) → Prop} {aP : ℕ}
  {hmP : ℕ → Bool} {labP : ℕ → List UInt8} {ext : List (TItem × Dig) → List UInt8 → List UInt8}

/-- **THE SIX MEMBERS OF J'S LATER-RUNGS SCHEDULE AGREE** (pairwise `LMemEq2`) at every reading of a family closed
under `take`, for two reader sets that agree on the values the members read: W2's data at every statement (`hdat`),
`Vn`, `un` at W2's round-`k + 1` messages (`hVn`), `Dn` at W3's (`hDn`), `Mn` at `zOf` once BASE has read its
round-0 message (`hMn`, `hM0`). -/
theorem ljSix_mem (Fam : List (TItem × Dig) → Prop) (hFt : ∀ X n, Fam X → Fam (X.take n))
    (Vn Vn' : List UInt8 → (Fin s3.rowVars → Bool) → Fin (2 ^ s3.codeLog) → K)
    (Dn Dn' : List UInt8 → Fin (2 ^ sB.codeLog) → K)
    (dat dat' : Sx → RungData K (Fin (2 ^ s2.codeLog)) (Fin s2.rowVars → Bool))
    (un un' : List UInt8 → Fin (2 ^ s3.codeLog) → K) (Mn Mn' : Z → Fin (2 ^ sB.codeLog) → K)
    (hdat : ∀ X, Fam X → dat (xOf X) = dat' (xOf X))
    (hVn : ∀ X ptr pm ds m ds', Fam X →
      cRd (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).RH W (X.drop a2) = some (ptr, pm, ds) →
        ptr[s2.rowVars + 1]? = some (m, ds') → Vn m = Vn' m ∧ un m = un' m)
    (hDn : ∀ X ptr pm ds m ds', Fam X →
      cRd (ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf).RH W (X.drop a3)
        = some (ptr, pm, ds) → ptr[s3.rowVars + 1]? = some (m, ds') → Dn m = Dn' m)
    (hMn : ∀ X ptr pm ds m ds' (Rr : Rounds), Fam X → cRd Rr W (X.drop aB) = some (ptr, pm, ds) →
      ptr[0]? = some (m, ds') → Rr.hasMsg 0 = true → ∀ X', Fam X' → Mn (zOf X') = Mn' (zOf X'))
    (hM0 : hasMsgB 0 = true) (Lr : List (TItem × Dig)) (hLr : Fam Lr) :
    List.Forall₂ (LMemEq2 W Lr)
      (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn bIn eB Dn hqB dat un Mn A
        eA aB hasMsgB labB zOf relB aP hmP labP ext)
      (ljSixCs U hbij s2 s3 sB hn2 hn3 hnB hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn eB Dn' hqB dat' un'
        Mn' A eA aB hasMsgB labB zOf relB aP hmP labP ext) := by
  have hT1 : ∀ n, Fam (Lr.take n) := fun n => hFt Lr n hLr
  have hT2 : ∀ n n', Fam ((Lr.take n).take n') := fun n n' => hFt _ n' (hT1 n)
  have hgY2 : ∀ m, Vn m = Vn' m →
      ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn m
        = ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn' m := by
    intro m hm
    unfold ljGY2
    rw [hm]
  have hgY3 : ∀ m, Dn m = Dn' m → ljGY3 sB hnB eB Dn m = ljGY3 sB hnB eB Dn' m := by
    intro m hm
    unfold ljGY3
    rw [hm]
  have hnd : ∀ X, Fam X →
      (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat
          (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn) (ljWt2 U s2 hn2 bIn) dat Vn un
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X)
        = (ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextDat
          (ljGY2 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf Vn') (ljWt2 U s2 hn2 bIn) dat' Vn' un'
          ((ljW2 U hbij s2 hn2 hq2 e2 B2 W a2 b2 kk xOf).nextX X) :=
    fun X hX => lm_nextDat X (hdat _ (hFt X _ hX))
      (fun ptr pm ds m ds' hc hm => hVn _ ptr pm ds m ds' (hFt X _ hX) hc hm)
  unfold ljSixCs ljCB sixCs
  rw [ljWt3_V Vn Vn', ljClaimB_V Vn Vn' Dn Dn']
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))))
  · -- W2h
    refine lm_head W Lr rfl (hdat _ (hT1 _)) (fun ptr pm ds m ds' hc hm => ?_)
    exact hgY2 m (hVn Lr ptr pm ds m ds' hLr hc hm).1
  · -- W2b
    refine lm_bat W Lr rfl (hdat _ (hT2 _ _)) (fun ptr pm ds m ds' hc _ hm => ?_)
    exact hgY2 m (hVn _ ptr pm ds m ds' (hT1 _) hc hm).1
  · -- W3h
    refine lm_head W Lr rfl (hnd _ (hT1 _)) (fun ptr pm ds m ds' hc hm => ?_)
    exact hgY3 m (hDn Lr ptr pm ds m ds' hLr hc hm)
  · -- W3b
    refine lm_bat W Lr rfl (hnd _ (hT2 _ _)) (fun ptr pm ds m ds' hc _ hm => ?_)
    exact hgY3 m (hDn _ ptr pm ds m ds' (hT1 _) hc hm)
  · -- BL
    have hdT := lm_baseDat_dT (L := ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf)
      (gY := ljGY3 sB hnB eB Dn) (gY₁ := ljGY3 sB hnB eB Dn') (Dn := Dn) (Dn₁ := Dn') (Mn := Mn) (Mn₁ := Mn')
      (Wt := LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn))
      (Lr.take aB) (zOf (Lr.take aB)) (hnd _ (hT2 _ _))
      (fun ptr pm ds m ds' hc hm => hDn _ ptr pm ds m ds' (hT2 _ _) hc hm)
    refine lm_baseHd W Lr rfl hdT.1 hdT.2 (fun ptr pm ds hc hne => ?_)
    obtain ⟨e, he⟩ : ∃ e, ptr[0]? = some e := by
      cases ptr with
      | nil => exact absurd rfl hne
      | cons e _ => exact ⟨e, rfl⟩
    exact lm_baseDat_m (hMn Lr ptr pm ds e.1 e.2 _ hLr hc he hM0 _ (hT1 _))
  · -- BP
    have hdT := lm_baseDat_dT (L := ljW3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf)
      (gY := ljGY3 sB hnB eB Dn) (gY₁ := ljGY3 sB hnB eB Dn') (Dn := Dn) (Dn₁ := Dn') (Mn := Mn) (Mn₁ := Mn')
      (Wt := LRungP.nextWt (ljWt3 U hbij s2 s3 hn2 hn3 hq2 hq3 e2 e3 B2 B3 W a2 b2 a3 b3 kk xOf nttLog Vn' bIn))
      ((Lr.take aP).take aB) (zOf ((Lr.take aP).take aB)) (hnd _ (hFt _ _ (hT2 _ _)))
      (fun ptr pm ds m ds' hc hm => hDn _ ptr pm ds m ds' (hFt _ _ (hT2 _ _)) hc hm)
    refine lm_baseTl W W aP hmP labP ext Lr rfl hdT.1 hdT.2 (fun ptr pm ds hc hl => ?_)
    obtain ⟨e, he⟩ : ∃ e, ptr[0]? = some e := by
      cases ptr with
      | nil => cases hl
      | cons e _ => exact ⟨e, rfl⟩
    exact lm_baseDat_m (hMn _ ptr pm ds e.1 e.2 _ (hT1 _) hc he hM0 _ (hT2 _ _))

end Inst

/-! ## 4. Fixtures -/

section NonVac

/-- Two head rounds and one tail round (`k = 0`). -/
def lmE0 : List UInt8 × List Dig := ([0], [])

def lmE1 : List UInt8 × List Dig := ([1], [])

def lmR : List UInt8 × List Dig := ([2], [])

/-- At `k = 0` with the head's `k + 2 = 2` rounds, index `k + 1` of the full reading is the head's last round. -/
theorem lm_fullOk : ([lmE0, lmE1] ++ [lmR])[1]? = some lmE1 := rfl

/-- **Failure fixture**: with only `k + 1 = 1` head rounds the same index reads the TAIL's round (`lmR`), not a head
round, so `lm_bat`'s length premise (`ptr.length = k + 2`) is needed. -/
theorem lm_shortFail : ([lmE0] ++ [lmR])[1]? ≠ some lmE1 := by
  intro h
  have h' : ([lmE0] ++ [lmR])[1]? = some lmR := rfl
  rw [h'] at h
  have h2 := congrArg (fun e => e.1) (Option.some.inj h)
  exact absurd h2 (by decide)

/-- The component's non-vacuity (gate convention): the BAT tail's state reads round `k + 1` inside the head's `k + 2`
rounds (`lm_fullOk`); failure fixture `lm_shortFail`. No probability bound. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := ([lmE0] ++ [lmR])[1]? ≠ some lmE1
  honestAccepts _ := ([lmE0, lmE1] ++ [lmR])[1]? = some lmE1

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), lm_shortFail, lm_fullOk⟩

end NonVac

end ZK60.Lib.SegmentRun.JTowerSound.LaterMem

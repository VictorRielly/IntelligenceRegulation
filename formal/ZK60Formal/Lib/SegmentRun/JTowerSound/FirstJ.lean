/-
D102 step 7, lane J7 tower soundness, record item 2: **J's first-rung instance `jfJ` of `JFirst`, built
(not assumed), and its weights premise `hW`** (the receiver's claim on the W2 message is the model's `nextVal`).

**The instance.** `jfJ` is ONE `JFirst` for J's first rung on its source shape `s` (for J: width `2^20`, `275` pads,
`275` checks, code `2^21`, `B6bTowerGeom.firstRungV2`): coordinates `μ := Fin (width + pads)` (message words, then
pads; the code's message INCLUDES the pads), the next message read by cell number (`ν := ℕ`), the encoder `encLin (ptsK
codeLog) (coefForm hn)` (the RS coefficient form at `evalPt`), the source read-out `ljSrc` and U part `ljUp` (the later
lane's, `LaterJ.lean`), U's words `jfUw` (word `j < mw` is coordinate `j`, word `mw + l` is pad coordinate `width + l`:
J's `/2` block tower encodes U with `mw = 13` words while `maskTargetAdd` reads `1 + 2·kr = 15`, so words `13`, `14`
are U's first two pads), J's decoders (`gMJ`, `gRJ`, `dec₂ = id`), the code's derivations (`p = gP`, `eF` the reading
of pairs, `t = checks` positions from `idxCnt` squeezes), the bind's round (`wT` squeezes, no message, draws in index
order `eQ = refl`) and the keyed labels `jfLab`. The chain data (`W`, `a₁`, `a₂`, `e`, `B`, `kr`, the key, the
statement reader `xOf`) and the three log readers (`datB`, `uB`, `gYP`) are parameters of `jfJ`; **`jfJL`** fixes the
log readers to `first_fs_adapt3`'s (`datLog` at `CfJ coef P wT`, `vfJ`, `aRJ`/`hRJ`; `uLog`; `gYlog` at the W2-root
label, roots read by `digOf?`).

**What is proved.**
* Column extension: `cExt` (a table on `Fin n` read on `Fin m`, zero past `n`), `layX` (a layout composed with
  `Fin.castLE`), **`coefOf_layX`**, **`jcCoefJ_layX`** (the closure lane's coefficient tables through the extended
  layouts ARE the extension by zero), `padC_cExt`, `firstBatch_cExt`, `tWt1_cExt`, **`termWt_cExt`**;
* `jfUw`, **`jfUw_up`** (U's word `j < mw + pads` read off the U part is cell `width + pads + j`);
* `jfLab`, **`jfJ`**, **`jfJL`**; the readers' premises by construction: **`jfJ_rdH`** (`ReadJ.readH`'s `hRn`, `hRm`,
  `hRl0`, `hRlf`, `hRlW`, `hRw` and the positions' width `idxCnt`), **`jfJ_rdB`** (`readB`'s at the BAT label),
  **`jfJL_adapt`** (`first_fs_adapt3`'s `hdatB`, `huB`, `hgYP`, `hlab`, `hmsg`, `hrootOf`), `jfJL_C` (the bind's
  claims at a statement are `padC (towerC coef P x.2.2) wT`);
* **`jfJ_hW`**: at `jfJ`, for every next message `Y`, the receiver's claim `dotK (firstW s w ts sc eps point) Y` IS
  `nextVal ε ρ Y J β` of the child's rung `childG P (some (x, θ))`, given the table identity `hT` and the reading's
  links (`nextVal_first`'s, plus `hJ`: the read positions are the executable's); the switch premises `hsrc`, `huw`,
  `hencS`, `hencU` are discharged here;
* **`jfJ_tabJ`**: `hT` at J's installed block parameters with the closure lane's tables read through the extended
  layouts `layX (jcLayA kr Q)`, `layX (jcLayH kr Q)` (`FirstTabJ.firstTab_J` transported by `termWt_cExt`);
  **`jfJL_hW`**: `jfJ_hW` at `jfJL` with that table, the claims reader's list `x.2.2 = acc` (`hx`) and the
  executable's acceptance.

Witness (`nonVacuity`): at `n = 2`, `Q = 1`, `mw = 1`, U's word `1` read by `jfUw` is the message's cell `4` (the
first U pad), where the later lane's `ljUw` reads a zero (failure fixture: the two read-outs differ); and the
extension of a one-column table is the table at column `0` and zero at the pad column `1`.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstTabJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.LaterJ
import ZK60Formal.Lib.SegmentRun.JTowerSound.Adapt3
import ZK60Formal.Lib.SegmentRun.JTowerSound.PosRd
import ZK60Formal.Lib.SegmentRun.JTowerSound.XOf
import ZK60Formal.Lib.SegmentRun.JTowerSound.FirstData

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JTowerSound.FirstJ

open ZK60.Sound
open ZK60.Exec
open ZK60.Exec.Block
open ZK60.B6b (firstBatch)
open ZK60.B6b.TowerExec (Shp WTerm generatorWeights evalPt absLbl keyBytes Role ptsK BlockSrc claimBatch)
open ZK60.J.Blk (towerC)
open ZK60.Lib.SegmentRun.JTower
open ZK60.Lib.SegmentRun.JTowerSound.LaterWeights
open ZK60.Lib.SegmentRun.JTowerSound.LaterJ
open ZK60.Lib.SegmentRun.JTowerSound.FirstNext (tWt1 termWt termWt_nil termWt_cons nextVal_first)
open ZK60.Lib.SegmentRun.JTowerSound.ClaimTab (colJ)
open ZK60.Lib.SegmentRun.JTowerSound.FirstTabJ (firstTab_J)
open ZK60.Lib.SegmentRun.JHonest.BlockSources
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.LayJ4 (jcLayA jcLayH)
open ZK60.Lib.SegmentRun.JRunSoundClosure.FourCut.AHJ4 (jcCoefJ jcCoefOf)
open ZK60.Circuit (GF gP)
open Finset

/-! ## 1. Column extension: the claims' tables on the code's message coordinates -/

section Ext

variable {K : Type} [Field K] {kr : ℕ}

/-- **A table on `Fin n` read on `Fin m`**: column `c < n` is the table's, zero past `n` (the pad columns). -/
def cExt {n m : ℕ} (C : (Fin kr → Bool) → Fin n → K) : (Fin kr → Bool) → Fin m → K :=
  fun b c => if h : (c : ℕ) < n then C b ⟨c, h⟩ else 0

/-- **A layout read on the wider coordinates** (`Fin.castLE`). -/
def layX {rows N n m : ℕ} (hle : n ≤ m) (ρ : Fin rows → Fin N → (Fin kr → Bool) × Fin n) :
    Fin rows → Fin N → (Fin kr → Bool) × Fin m :=
  fun i s => ((ρ i s).1, Fin.castLE hle (ρ i s).2)

theorem cExt_zero {n m : ℕ} : cExt (m := m) (0 : (Fin kr → Bool) → Fin n → K) = 0 := by
  funext b c
  unfold cExt
  split_ifs <;> rfl

theorem cExt_add {n m : ℕ} (A B : (Fin kr → Bool) → Fin n → K) :
    cExt (m := m) (A + B) = cExt A + cExt B := by
  funext b c
  simp only [cExt, Pi.add_apply]
  split_ifs <;> simp

/-- **The coefficient table through the extended layout is the extension by zero.** -/
theorem coefOf_layX {rows N n m : ℕ} (hle : n ≤ m) (ρ : Fin rows → Fin N → (Fin kr → Bool) × Fin n)
    (w : Block.ZClaim → Fin rows → Fin N → K) (z : Block.ZClaim) :
    jcCoefOf (layX hle ρ) w z = cExt (jcCoefOf ρ w z) := by
  funext b c
  unfold jcCoefOf cExt layX
  by_cases h : (c : ℕ) < n
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
    have e : ((ρ i s).1, Fin.castLE hle (ρ i s).2) = (b, c) ↔ ρ i s = (b, ⟨c, h⟩) := by
      generalize ρ i s = pr
      rcases pr with ⟨b', c'⟩
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (e.mp h1) h2
    · exact absurd (e.mpr h2) h1
    · rfl
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine sum_eq_zero fun i _ => sum_eq_zero fun s _ => ite_eq_right_of_eq_false _ _ (eq_false ?_)
    intro he
    have h2 := congrArg (fun p : (Fin kr → Bool) × Fin m => (p.2 : ℕ)) he
    simp only [Fin.val_castLE] at h2
    have := (ρ i s).2.2
    omega

variable [Algebra GF K]

/-- **The closure lane's coefficient tables through the extended layouts are the extension by zero**, every role. -/
theorem jcCoefJ_layX (U : K) (rA rH lc Q : ℕ) {n m : ℕ} (hle : n ≤ m)
    (ρA : Fin rA → Fin (2 ^ lc + Q) → (Fin kr → Bool) × Fin n) (ρH : Fin rH → Fin (2 ^ lc + Q) → (Fin kr → Bool) × Fin n)
    (cm : Cm) (z : Block.ZClaim) :
    jcCoefJ U rA rH lc Q (layX hle ρA) (layX hle ρH) cm z = cExt (jcCoefJ U rA rH lc Q ρA ρH cm z) := by
  cases cm <;> first
    | exact coefOf_layX hle ρA _ z
    | exact coefOf_layX hle ρH _ z
    | exact (cExt_zero (m := m) (n := n)).symm

end Ext

section ExtTab

variable {K : Type} [Field K] {kr n m : ℕ}

theorem padC_cExt {nq : ℕ} (C : Fin nq → (Fin kr → Bool) → Fin n → K) (wT : ℕ) (q : Fin wT) :
    padC (fun q => cExt (m := m) (C q)) wT q = cExt (padC C wT q) := by
  unfold padC
  split_ifs
  · rfl
  · exact cExt_zero.symm

theorem firstBatch_cExt {Q : Type} [Fintype Q] (C : Q → (Fin kr → Bool) → Fin n → K) (θ : Q → K) :
    firstBatch (fun q => cExt (m := m) (C q)) θ = cExt (firstBatch C θ) := by
  funext b c
  unfold firstBatch cExt
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : (c : ℕ) < n <;> simp [h]

variable [Algebra GF K] (U : K)

/-- **One term's table read through wider columns is the extension by zero**, when both column maps are the
identity on the span `j < width ≤ n`. -/
theorem tWt1_cExt (width : ℕ) (hw : width ≤ n) (col : ℕ → Fin n) (col' : ℕ → Fin m)
    (hc : ∀ j < width, (col j : ℕ) = j) (hc' : ∀ j < width, (col' j : ℕ) = j) (t : WTerm) :
    tWt1 U kr width col' t = cExt (tWt1 U kr width col t) := by
  funext b c
  unfold tWt1 cExt
  by_cases h : (c : ℕ) < n
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have e : col' j = c ↔ col j = ⟨c, h⟩ := by
      simp only [Fin.ext_iff, hc' j hj', hc j hj']
    simp only [e]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    refine sum_eq_zero fun j hj => ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨-, he⟩
    have h2 := congrArg Fin.val he
    rw [hc' j (mem_range.mp hj)] at h2
    have := mem_range.mp hj
    omega

/-- **The terms' table read through wider columns is the extension by zero.** -/
theorem termWt_cExt (width : ℕ) (hw : width ≤ n) (col : ℕ → Fin n) (col' : ℕ → Fin m)
    (hc : ∀ j < width, (col j : ℕ) = j) (hc' : ∀ j < width, (col' j : ℕ) = j) :
    ∀ ts : List WTerm, termWt U kr width col' ts = cExt (termWt U kr width col ts)
  | [] => by rw [termWt_nil, termWt_nil, cExt_zero]
  | t :: ts => by
    rw [termWt_cons, termWt_cons, termWt_cExt width hw col col' hc hc' ts, tWt1_cExt U width hw col col' hc hc' t,
      cExt_add]

end ExtTab

/-! ## 2. U's words on the U part -/

section Uw

variable {K : Type} [Field K]

/-- **U's words**: word `j < mw` is coordinate `j`; word `mw + l` is pad coordinate `n + l` (U's pads continue U's
words in the message, `maskTargetAdd` reading `1 + 2·kr ≥ mw` of them). -/
def jfUw (n Q mw : ℕ) (v : Fin (n + Q) → K) (j : ℕ) : K :=
  if j < mw then (if h : j < n + Q then v ⟨j, h⟩ else 0)
  else (if h' : n + (j - mw) < n + Q then v ⟨n + (j - mw), h'⟩ else 0)

/-- **U's word `j` read off the U part is the message's cell `n + Q + j`**, for every `j < mw + Q`. -/
theorem jfUw_up (n Q mw : ℕ) (hmw : mw ≤ n) (Y : ℕ → K) (j : ℕ) (hj : j < mw + Q) :
    jfUw n Q mw (ljUp n Q mw Y) j = Y (n + Q + j) := by
  unfold jfUw ljUp
  by_cases h1 : j < mw
  · simp only [h1, show j < n + Q by omega, ↓reduceDIte, ↓reduceIte]
  · simp only [h1, show n + (j - mw) < n + Q by omega, ↓reduceDIte, ↓reduceIte,
      show ¬ (n + (j - mw) < mw) by omega, show ¬ (n + (j - mw) < n) by omega]
    congr 1
    omega

end Uw

/-! ## 3. The instance -/

section Inst

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))

/-- **The keyed labels of the first rung's rounds**: the mask sum, the `kr` fold rounds, the W2 root, the BAT. -/
def jfLab (kk : Option Dig) (kr i : ℕ) : List UInt8 :=
  keyBytes kk ++ (if i = 0 then ascii "b6b-source-fold-mask-sum" else if i ≤ kr then ascii "b6b-source-fold-round"
    else if i = kr + 1 then ascii "b6b-bind-w2-before-old-positions" else ascii "b6b-w2-bat-weights")

/-- **J's first rung on source shape `s`** (built): the code's derivations, the RS coefficient-form encoder at
`evalPt` on the message words and pads, the switch's read-outs `ljSrc`/`ljUp`/`jfUw`, J's decoders, the bind's round
(`wT` squeezes, no message), every head round a message with the keyed labels `jfLab`; the chain data and the log
readers are parameters. -/
noncomputable def jfJ {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
    (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K) :
    JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxJ (QB L) where
  p := gP
  eF := Equiv.ofBijective _ hbij
  h := s.codeLog
  enc := encLin (ptsK s.codeLog) (coefForm hn)
  e := e
  kr := kr
  uw := jfUw s.width s.pads mw
  src := ljSrc s.width s.pads
  upart := ljUp s.width s.pads mw
  wT := wT
  eQ := Equiv.refl _
  W := W
  a₁ := a₁
  hasMsg₁ := fun _ => false
  lab₁ := fun _ => []
  xOf₁ := xOf
  dec₁ := id
  rel₁ := fun _ => True
  t := s.checks
  m2 := idxCnt s.checks s.checks
  hnQ := hnQ
  gM := gMJ U
  gR := gRJ U
  B := B
  a₂ := a₂
  hasMsg₂ := fun _ => true
  lab₂ := jfLab kk kr
  dec₂ := id
  rel₂ := fun _ => True
  datB := datB
  uB := uB
  gYP := gYP

variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)

/-- **`jfJ` with the log readers of `first_fs_adapt3`**: the bind's data `datLog` at the tables `CfJ coef P wT`, the
values `vfJ U P wT` and the roots `aRJ`/`hRJ`; U's row `uLog`; the W2 message `gYlog` at the W2-root label, the root
read by `digOf?`, the table `xW2`. -/
noncomputable def jfJL (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (pos : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (P : BlockParams)
    (xW2 : List (QB L × Dig) → Dig → ℕ → K) :
    JFirst K (Fin (s.width + s.pads)) ℕ (Fin wT) (List UInt8) (List UInt8) SxJ (QB L) :=
  jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf
    (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ)
    (uLog tags L h64 A absOf U nA dA dH pos rows aRJ hRJ)
    (fun Pl => ZK60.B6b.gYlog (absLbl (ascii "b6b-bind-w2-before-old-positions")) digOf? xW2 (proverLog A Pl))

variable (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
  (uB : List (QB L × Dig) → SxJ → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)

/-- **`ReadJ.readH`'s reader premises at `jfJ`** (the head's rounds `R₂h`): `kr + 2` rounds, every one a message,
the keyed labels, widths `1` up to `kr` and `idxCnt` at the positions. -/
theorem jfJ_rdH :
    (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.n = kr + 2
    ∧ (∀ i, i < kr + 2 → (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.hasMsg i = true)
    ∧ (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab 0
        = keyBytes kk ++ ascii "b6b-source-fold-mask-sum"
    ∧ (∀ i, 1 ≤ i → i ≤ kr → (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab i
        = keyBytes kk ++ ascii "b6b-source-fold-round")
    ∧ (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.lab (kr + 1)
        = keyBytes kk ++ ascii "b6b-bind-w2-before-old-positions"
    ∧ (∀ i, i ≤ kr → (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.w i = 1)
    ∧ (jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₂h.w (kr + 1)
        = idxCnt s.checks s.checks := by
  refine ⟨rfl, fun _ _ => rfl, rfl, fun i h1 h2 => ?_, ?_, fun i hi => ?_, ?_⟩
  · show jfLab kk kr i = _
    unfold jfLab
    simp only [show ¬ (i = 0) by omega, h2, ↓reduceIte]
  · show jfLab kk kr (kr + 1) = _
    unfold jfLab
    simp only [show ¬ (kr + 1 = 0) by omega, show ¬ (kr + 1 ≤ kr) by omega, ↓reduceIte]
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w i = 1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [ZK60.B6b.RungRd.w_zero]
      rfl
    · rw [ZK60.B6b.RungRd.w_fold _ hi0 hi]
      rfl
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w (kr + 1) = _
    exact ZK60.B6b.RungRd.w_cols _

/-- **`ReadJ.readB`'s reader premises at `jfJ`** (the BAT round `R₃ labB`): one round, a message under `labB`, width
`1 + 2·checks`. -/
theorem jfJ_rdB (labB : List UInt8) :
    1 ≤ ((jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).n
    ∧ ((jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).hasMsg 0 = true
    ∧ ((jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).lab 0 = labB
    ∧ ((jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).R₃ labB).w 0 = 1 + 2 * s.checks := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · show 1 ≤ kr + 3 - (kr + 2)
    omega
  · show (ZK60.B6b.rungRdCode (ν := ℕ) gP (Equiv.ofBijective _ hbij) s.codeLog kr s.checks
      (idxCnt s.checks s.checks) hnQ (gMJ U) (gRJ U) (fun _ _ => 0)).w (kr + 2 + 0) = _
    exact ZK60.B6b.RungRd.w_bat _

theorem digOf_toList (x : List UInt8) (r : Dig) (h : digOf? x = some r) : x = r.toList := by
  unfold digOf? at h
  split_ifs at h with hx
  cases h
  rfl

/-- **`first_fs_adapt3`'s instance premises at `jfJL`** (absorbs read by `absDigC (chainEncB ..)`, as there). -/
theorem jfJL_adapt (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (pos : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (P : BlockParams)
    (xW2 : List (QB L × Dig) → Dig → ℕ → K) :
    (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).datB
        = datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ
    ∧ (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).uB
        = uLog tags L h64 A absOf U nA dA dH pos rows aRJ hRJ
    ∧ (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).gYP
        = (fun Pl => ZK60.B6b.gYlog (absLbl (ascii "b6b-bind-w2-before-old-positions")) digOf? xW2 (proverLog A Pl))
    ∧ (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).lab₂ (kr + 1)
        = keyBytes kk ++ ascii "b6b-bind-w2-before-old-positions"
    ∧ (jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).hasMsg₂
        (kr + 1) = true
    ∧ (∀ x r, digOf? ((jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P
        xW2).dec₂ x) = some r → x = r.toList) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, fun x r h => digOf_toList x r h⟩
  show jfLab kk kr (kr + 1) = _
  unfold jfLab
  simp only [show ¬ (kr + 1 = 0) by omega, show ¬ (kr + 1 ≤ kr) by omega, ↓reduceIte]

/-- The bind's claims at a statement are the padded tower tables of the statement's claims list. -/
theorem jfJL_C (tags : Role → MTag) (h64 : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (pos : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
    (coef : Cm → Block.ZClaim → (Fin kr → Bool) → Fin (s.width + s.pads) → K) (P : BlockParams)
    (xW2 : List (QB L × Dig) → Dig → ℕ → K) (Pl : List (QB L × Dig)) (x : SxJ) :
    ((jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64 A absOf nA dA dH pos rows coef P xW2).datB Pl x).C
      = padC (towerC coef P x.2.2) wT := by
  show (datLog tags L h64 A absOf nA dA dH pos rows (CfJ coef P wT) (vfJ U P wT) aRJ hRJ Pl x).C = _
  unfold datLog
  split <;> rfl

end Inst

/-! ## 4. The weights premise `hW` at the instance -/

section HW

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K] (U : K) (hU : U ^ 2 = algebraMap GF K 7)
  (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U))
variable {L : ℕ} (s : Shp) (hn : 0 < s.width) (hnQ : s.checks ≤ idxCnt s.checks s.checks * 4)
  (mw e kr B wT : ℕ) (W : UInt64 → ℕ) (a₁ a₂ : ℕ) (kk : Option Dig) (xOf : List (TItem × Dig) → SxJ)

include hU in
/-- **`hW` at `jfJ`**: the receiver's claim on every next message `Y` is the child rung's `nextVal`, given the table
identity `hT` and the reading's links; the switch premises are discharged. -/
theorem jfJ_hW
    (datB : List (QB L × Dig) → SxJ →
      ZK60.B6b.BindData K (Fin (2 ^ s.codeLog)) (Fin (s.width + s.pads)) (Fin wT) kr)
    (uB : List (QB L × Dig) → SxJ → Fin (2 ^ s.codeLog) → K) (gYP : List (QB L × Dig) → List UInt8 → ℕ → K)
    (hmw : mw ≤ s.width) (hu2 : 1 + 2 * kr ≤ mw + s.pads) (h64 : s.width < 2 ^ 64)
    (Pl : List (QB L × Dig)) (x : SxJ) (θ : Fin wT → K) (ts : List WTerm)
    (hT : firstBatch (datB Pl x).C θ = termWt U kr s.width (ljCol s.width s.pads hn) ts)
    (nttLog : ℕ) (nxt : Shp) (pos : Fin s.checks → ℕ) (aq uq : Fin s.checks → Fp2) (w point : List Fp2)
    (sc eps : Fp2) (hgw : generatorWeights nttLog s mw nxt (List.ofFn fun q => (pos q, aq q, uq q)) = some w)
    (hk : point.length = kr) (hp : ∀ x ∈ point, x.Canon)
    (hfit : s.width + s.pads + (1 + 2 * kr) ≤ nxt.rows * nxt.width) (hac : ∀ q, (aq q).Canon ∧ (uq q).Canon)
    (hscC : sc.Canon) (Y : ℕ → K) (Jq : Fin s.checks → Fin (2 ^ s.codeLog)) (hJ : ∀ q, (Jq q : ℕ) = pos q)
    (β : Option (Fin s.checks × Bool) → K) (ε : K) (ρ : ℕ → K)
    (hρ : ∀ j < kr, (point.getD j Fp2.zero).toK U = ρ j) (hsc : sc.toK U = β none) (heps : eps.toK U = ε)
    (ha : ∀ q, (aq q).toK U = β (some (q, false))) (hu : ∀ q, (uq q).toK U = β (some (q, true))) :
    dotK U (firstW s w ts sc eps point) Y
      = ((jfJ U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf datB uB gYP).childG Pl (some (x, θ))).nextVal ε ρ Y Jq β := by
  show _ = (ZK60.B6b.binLaterRung (encLin (ptsK s.codeLog) (coefForm hn)) e kr (firstBatch (datB Pl x).C θ)
    (jfUw s.width s.pads mw) (ljSrc s.width s.pads) (ljUp s.width s.pads mw)).nextVal ε ρ Y Jq β
  rw [hT]
  exact nextVal_first U hU (encLin (ptsK s.codeLog) (coefForm hn)) e kr (ljCol s.width s.pads hn)
    (jfUw s.width s.pads mw) (ljSrc s.width s.pads) (ljUp s.width s.pads mw) nttLog mw s nxt pos aq uq w point ts sc eps
    hgw hk hp hfit hac hscC Y Y Jq β ε ρ hρ hsc heps ha hu
    (fun i hi => ljSrc_col s.width s.pads hn Y i hi)
    (fun j hj => jfUw_up s.width s.pads mw hmw Y j (by omega))
    (fun q => by rw [ljEnc_src s.codeLog s.width s.pads hn h64 Y (Jq q), hJ q])
    (fun q => by rw [ljEnc_up s.codeLog s.width s.pads mw hn h64 hmw Y (Jq q), hJ q])

variable (tag : MTag) (ioIn ioOut : ℕ) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
  (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)

include hU in
/-- **The table identity at J's installed block parameters**, on the code's message coordinates: the closure lane's
tables read through the extended layouts `layX (jcLayA kr Q)`, `layX (jcLayH kr Q)`, batched at the draws `θ`, ARE
the claim terms' table with the message's columns `ljCol` (the first `2^20` coordinates; zero on the pads). -/
theorem jfJ_tabJ (hsw : s.width = shieldA.width) (hle : 2 ^ 20 ≤ s.width + s.pads) (H : HIn → Dig) (k : ℕ)
    (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc) (t' : Tr)
    (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t'))
    (rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tg, ts))
    (hθ : ∀ q : Fin (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U) :
    firstBatch (padC (towerC (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT) θ
      = termWt U kr s.width (ljCol s.width s.pads hn) ts := by
  have e1 : towerC (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
      (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc
      = fun q => cExt (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc q) :=
    funext fun q => jcCoefJ_layX U rA rH 14 Q hle (jcLayA kr Q) (jcLayH kr Q) _ _
  have e2 := firstTab_J tag ioIn ioOut checkOpening Rp U hU H k core t bga rs acc t' h kr rA rH Q hsrc hrA hrH hkr hnw θ
    hcb hθ
  have hwA : shieldA.width = 2 ^ 20 := rfl
  have e3 := termWt_cExt (kr := kr) U shieldA.width (le_of_eq hwA) (colJ shieldA) (ljCol s.width s.pads hn)
    (fun j hj => Nat.mod_eq_of_lt hj) (fun j hj => Nat.mod_eq_of_lt (by omega)) ts
  have e4 : termWt U kr s.width (ljCol s.width s.pads hn) ts = termWt U kr shieldA.width (ljCol s.width s.pads hn) ts :=
    congrArg (fun w => termWt U kr w (ljCol s.width s.pads hn) ts) hsw
  rw [e1, show padC (fun q => cExt (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
      (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc q)) wT
      = fun q => cExt (padC (towerC (jcCoefJ U rA rH 14 Q (jcLayA kr Q) (jcLayH kr Q))
        (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc) wT q) from funext (padC_cExt _ wT),
    firstBatch_cExt, e4, e3]
  exact congrArg cExt e2

include hU in
/-- **`hW` at `jfJL` at J's installed block parameters**: with the closure lane's tables read through the extended
layouts and the claims reader's list `x.2.2 = acc` (`hx`, the reading of the executable's accepting claims), the
receiver's claim on every next message `Y` is the child rung's `nextVal`. No table premise left. -/
theorem jfJL_hW (tags : Role → MTag) (h64L : 64 ≤ L) {γ : Type} (A : OC (QB L) Dig γ)
    (absOf : QB L → Option Dig) (nA dA dH : ℕ) (posT : Fin (2 ^ s.codeLog) → ℕ) (rows : ℕ)
    (xW2 : List (QB L × Dig) → Dig → ℕ → K) (hsw : s.width = shieldA.width) (hle : 2 ^ 20 ≤ s.width + s.pads)
    (H : HIn → Dig) (k : ℕ) (core : Core) (t : Tr) (bga : Fp2 × Fp2 × Fp2) (rs : List SlotRec) (acc : Acc)
    (t' : Tr) (h : blockSlots H (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) core t = .ok (bga, rs, acc, t'))
    (rA rH Q : ℕ) {src : BlockSrc}
    (hsrc : mapShieldClaims acc.claims.a acc.claims.h (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k).logupSumClaim
      = some src)
    (hrA : 2502 ≤ rA) (hrH : 2604 ≤ rH) (hkr : 76 ≤ 2 ^ kr)
    (hnw : (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length ≤ wT)
    (θ : Fin wT → K) {kk' width' : ℕ} {az : Bool} {ws : List Fp2} {tg : Fp2} {ts : List WTerm}
    (hcb : claimBatch kk' width' az [(0, src.a), (36, src.h)] ws = some (tg, ts))
    (hθ : ∀ q : Fin (ZK60.J.Blk.towerClaims (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) acc).length,
      θ ⟨q.1, lt_of_lt_of_le q.2 hnw⟩ = (ws.getD q.1 Fp2.zero).toK U)
    (hmw : mw ≤ s.width) (hu2 : 1 + 2 * kr ≤ mw + s.pads) (h64 : s.width < 2 ^ 64)
    (Pl : List (QB L × Dig)) (x : SxJ) (hx : x.2.2 = acc)
    (nttLog : ℕ) (nxt : Shp) (pos : Fin s.checks → ℕ) (aq uq : Fin s.checks → Fp2) (w point : List Fp2)
    (sc eps : Fp2) (hgw : generatorWeights nttLog s mw nxt (List.ofFn fun q => (pos q, aq q, uq q)) = some w)
    (hk : point.length = kr) (hp : ∀ x ∈ point, x.Canon)
    (hfit : s.width + s.pads + (1 + 2 * kr) ≤ nxt.rows * nxt.width) (hac : ∀ q, (aq q).Canon ∧ (uq q).Canon)
    (hscC : sc.Canon) (Y : ℕ → K) (Jq : Fin s.checks → Fin (2 ^ s.codeLog)) (hJ : ∀ q, (Jq q : ℕ) = pos q)
    (β : Option (Fin s.checks × Bool) → K) (ε : K) (ρ : ℕ → K)
    (hρ : ∀ j < kr, (point.getD j Fp2.zero).toK U = ρ j) (hsc : sc.toK U = β none) (heps : eps.toK U = ε)
    (ha : ∀ q, (aq q).toK U = β (some (q, false))) (hu : ∀ q, (uq q).toK U = β (some (q, true))) :
    dotK U (firstW s w ts sc eps point) Y
      = ((jfJL U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64L A absOf nA dA dH posT rows
          (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
          (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) xW2).childG Pl (some (x, θ))).nextVal ε ρ Y Jq β := by
  have hC := jfJL_C U hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf tags h64L A absOf nA dA dH posT rows
    (jcCoefJ U rA rH 14 Q (layX hle (jcLayA kr Q)) (layX hle (jcLayH kr Q)))
    (ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k) xW2 Pl x
  rw [hx] at hC
  have hT := (congrArg (fun C => firstBatch C θ) hC).trans
    (jfJ_tabJ U hU s hn kr wT tag ioIn ioOut checkOpening Rp hsw hle H k core t bga rs acc t' h rA rH Q hsrc hrA hrH
      hkr hnw θ hcb hθ)
  exact jfJ_hW U hU hbij s hn hnQ mw e kr B wT W a₁ a₂ kk xOf _ _ _ hmw hu2 h64 Pl x θ ts hT nttLog nxt pos aq uq w
    point sc eps hgw hk hp hfit hac hscC Y Jq hJ β ε ρ hρ hsc heps ha hu

end HW

/-! ## Fixtures -/

/-- The fixture's message cells: cell `i` holds `i`. -/
def jfNvY : ℕ → GF := fun i => (i : GF)

/-- The fixture's one-column table: `1` at every row and column. -/
def jfNvT : (Fin 1 → Bool) → Fin 1 → GF := fun _ _ => 1

/-- The component's non-vacuity (gate convention): at `n = 2`, `Q = 1`, `mw = 1`, U's word `1` read by `jfUw` off the
U part is the message's cell `4` (U's first pad), where the later lane's `ljUw` reads a zero (failure fixture); the
extension of a one-column table to two columns is the table at column `0` and zero at the pad column `1`. The module
proves identities, no probability bound. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := (1 : ℕ) ≤ 2 ∧ (1 : ℕ) < 1 + 1
  honestAccepts _ := jfUw 2 1 1 (ljUp 2 1 1 jfNvY) 1 = jfNvY 4
    ∧ ljUw 2 1 (ljUp 2 1 1 jfNvY) 1 = 0
    ∧ cExt (m := 2) jfNvT (fun _ => false) 0 = 1 ∧ cExt (m := 2) jfNvT (fun _ => false) 1 = 0

theorem nonVacuity : NonVacuityWitness nonVacuitySpec := by
  refine ⟨(), ⟨by norm_num, by norm_num⟩, jfUw_up 2 1 1 (by norm_num) jfNvY 1 (by norm_num), ?_, ?_, ?_⟩
  · simp [ljUw, ljUp]
  · simp [cExt, jfNvT]
  · simp [cExt]

end ZK60.Lib.SegmentRun.JTowerSound.FirstJ

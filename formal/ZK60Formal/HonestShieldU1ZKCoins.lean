/-
D63 Item (7), Wave 4-part2 (`HonestShieldU1ZKCoins.lean`):
instantiates the concrete W16R2 Shieldstral-1.0-3B T128 (`export_u1`, `w16r2Prm = ⟨14, 2, 280, 280⟩`,
depth `15`, `Q = 280`, `A = 2504` rows, `H = 2606` rows) product coin space
  `ShdU1Coins := ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec`
(with `π := id`, `shdU1Coins_hpi`, and `shdU1Coins_h512 : 2^512 ∣ Fintype.card ShdU1Coins`),
defines the exact coin projections `shdU1EpBase`, `shdU1BndRndOf`, `shdU1IncRndOf`, `shdU1BlkRndOf`,
`shdU1OutcRndOf` feeding W16R2 honest provers, and builds the uniform 112-tree leaf-salt reader
(`shdU1LeafSalt`), single-salt updater (`shdU1CoinsSetLeaf`), non-salt invariance lemmas across all
projections, salt-matching lemmas, and the three combinatorial leaf-freshness / collision theorems
(`freshU1LeafSalt_card`, `coll_pair_twoU1LeafSalts_card`, `cond_freshU1LeafSalt_card`) discharging
all `2,770,944` leaf obligations across all 112 W16R2 Merkle trees.

Maximizes reuse of `HonestShieldZKCoins`, `HonestShieldZKSaltSplit`, `HonestShieldZKFixedLib`, and
`HonestShieldU1ZKViewBridge` (`ShdTreeId`, `extSalt`, `extSalt_lt`, `packSegMA`, `cfsCoefAt`,
`rowMsgQ`, `rowPadFpQ`, `packSiteMaskQ`, `packProxMaskQ`, `packStdPadsQ`, `packHPadsQ`, `packHURawQ`).

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldZKFixedLib
import ZK60Formal.HonestShieldU1BlockTables
import ZK60Formal.HonestShieldU1ZKViewBridge
import ZK60Formal.HonestShieldU1ZK

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open Finset ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.ProtocolClassify ZK60.TokenRun
open ZK60.HonestShield
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)

/-! ## 1. Concrete W16R2 product coin space `ShdU1Coins` & uniform projection `π := id` -/

/-- Concrete product coin space for the full 28-segment W16R2 Shieldstral `export_u1` honest prover:
Level-1 coins (`TE`, `B_0..26` at `Q = 280` / depth `15`, `A_0..27`, `H_0..27` polynomials + leaf salts)
paired with Level-2 coins (`28` segments' CFS sumcheck mask coefficients + `M`-table pads/b/u + `M` leaf salts). -/
abbrev ShdU1Coins : Type := ShdViewCoins GF shdP_K shdU1_L1Spec shdP_L2Spec

noncomputable instance instInhabitedShdU1Coins : Inhabited ShdU1Coins :=
  ⟨Classical.choice inferInstance⟩

/-- `π := id` preserves the uniform distribution on `ShdU1Coins` trivially (`hπ` of `ShdU1ZKProgWitness`). -/
theorem shdU1Coins_hpi :
    (PMF.uniformOfFintype ShdU1Coins).map (id : ShdU1Coins → ShdU1Coins) = PMF.uniformOfFintype ShdU1Coins :=
  PMF.map_id _

/-- `2^512 ∣ Fintype.card ShdU1Coins` (`h512` of `ShdU1ZKCountWitness`), directly from `dvd_512_shdU1ViewCoins`. -/
theorem shdU1Coins_h512 : 2 ^ 512 ∣ Fintype.card ShdU1Coins :=
  dvd_512_shdU1ViewCoins

/-! ## 2. Exact coin projections feeding W16R2 honest provers -/

/-- Input endpoint opening randomness `shdU1EpBase : ShdU1Coins → EpxSalt 6` from `c.1.1` (`TE` coins).
Row layout matches `shdP_epTable` / `checkTokenEp`:
- row `0`: token data (overwritten by `epxMsg`), pad `datPads 0`,
- rows `1..2`: site-mask pair `siteRows (0, true/false)`,
- rows `3..4`: proximity pair `proxRows (true/false)`,
- row `5`: unused 6th row (`msgs := 0`, pad `datPads 1`). -/
def shdU1EpBase (c : ShdU1Coins) : EpxSalt 6 where
  msgs := fun r col =>
    if r.val = 1 then rowMsgQ (c.1.1.1.2.1 (⟨0, by decide⟩, true)) col
    else if r.val = 2 then rowMsgQ (c.1.1.1.2.1 (⟨0, by decide⟩, false)) col
    else if r.val = 3 then rowMsgQ (c.1.1.1.2.2 true) col
    else if r.val = 4 then rowMsgQ (c.1.1.1.2.2 false) col
    else 0
  pads := fun r p =>
    if r.val = 0 then c.1.1.1.1 ⟨0, by decide⟩ p
    else if r.val = 1 then c.1.1.1.2.1 (⟨0, by decide⟩, true) (Sum.inr p)
    else if r.val = 2 then c.1.1.1.2.1 (⟨0, by decide⟩, false) (Sum.inr p)
    else if r.val = 3 then c.1.1.1.2.2 true (Sum.inr p)
    else if r.val = 4 then c.1.1.1.2.2 false (Sum.inr p)
    else c.1.1.1.1 ⟨1, by decide⟩ p
  salts := c.1.1.2
  paths := fun _ => []

/-- W16R2 boundary `k : Fin 27` randomness `BndRandU1` (`Q = 280`, `2^15` salts) projected from `c.1.2.1 k` (`B_0..26`). -/
def shdU1BndRndOf (c : ShdU1Coins) (k : Fin 27) : BndRandU1 where
  bMask := packSiteMaskQ (c.1.2.1 k).1.2.1
  bProx := packProxMaskQ (c.1.2.1 k).1.2.2
  bPads := packStdPadsQ (c.1.2.1 k).1
  bSalts := extSalt (c.1.2.1 k).2

/-- W16R2 Stage IN-C randomness `IncRandU1` (`Q = 256` on `A_0/H_0`, `BndRandU1` on `B_0`) projected from
`c.1.2.2 0` (`A_0, H_0`), `c.1.2.1 0` (`B_0`), and `c.2 0` (`M_0` + 4 slot CFS masks). -/
noncomputable def shdU1IncRndOf (c : ShdU1Coins) : IncRandU1 :=
  let ah0 : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩ := c.1.2.2 ⟨0, by decide⟩
  let b0 := shdU1BndRndOf c ⟨0, by decide⟩
  let l20 := c.2 ⟨0, by decide⟩
  { aMask := packSiteMaskQ ah0.1.1.2.1
    aProx := packProxMaskQ ah0.1.1.2.2
    aPads := packStdPadsQ ah0.1.1
    aSalts := extSalt ah0.2.1
    hMask := packSiteMaskQ ah0.1.2.2.2.1
    hProx := packProxMaskQ ah0.1.2.2.2.2
    hURaw := packHURawQ ah0.1.2
    hPads := packHPadsQ ah0.1.2
    hSalts := extSalt ah0.2.2
    bMask := b0.bMask
    bProx := b0.bProx
    bPads := b0.bPads
    bSalts := b0.bSalts
    mA := packSegMA ⟨0, by decide⟩ l20
    mBRe := l20.1.2.2.1 true
    mBIm := l20.1.2.2.1 false
    mURe := l20.1.2.2.2 true
    mUIm := l20.1.2.2.2 false
    mSalts := extSalt l20.2 }

/-- Interior W16R2 block `k : Fin 26` randomness `BlkU1Rand` (`A: 222` site mask + `2504×280` pads + `2^15` salts;
`H: 88` site mask + `2606×280` pads + `2^15` salts; `M: Fin 23`, `2^12` salts; `bnd := shdU1BndRndOf c (k + 1)`)
projected from segment `s = k + 1`. -/
noncomputable def shdU1BlkRndOf (c : ShdU1Coins) (k : Fin 26) : BlkU1Rand :=
  let s : Fin 28 := ⟨k.val + 1, by omega⟩
  have hs0 : s.val ≠ 0 := by dsimp [s]; omega
  have hs27 : s.val ≠ 27 := by dsimp [s]; omega
  have hah : shdU1_L1Spec.ah s = ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ := by
    dsimp [shdU1_L1Spec]
    rw [ite_eq_right hs0, ite_eq_right hs27]
  have hns : shdSegNS s = 23 := by
    dsimp [shdSegNS]
    rw [ite_eq_right hs0, ite_eq_right hs27]
  let ahk : PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ := hah ▸ c.1.2.2 s
  let l2k := c.2 s
  { aMask := packSiteMaskQ ahk.1.1.2.1
    aProx := packProxMaskQ ahk.1.1.2.2
    aPads := packStdPadsQ ahk.1.1
    aSalts := extSalt ahk.2.1
    hMask := packSiteMaskQ ahk.1.2.2.2.1
    hProx := packProxMaskQ ahk.1.2.2.2.2
    hURaw := packHURawQ ahk.1.2
    hPads := packHPadsQ ahk.1.2
    hSalts := extSalt ahk.2.2
    mA := fun t => packSegMA s l2k ⟨t.val, by omega⟩
    mBRe := l2k.1.2.2.1 true
    mBIm := l2k.1.2.2.1 false
    mURe := l2k.1.2.2.2 true
    mUIm := l2k.1.2.2.2 false
    mSalts := extSalt l2k.2
    bnd := shdU1BndRndOf c ⟨k.val + 1, by omega⟩ }

/-- Stage OUT-C randomness `OutcRand` (`Q = 256` on `A_27/H_27/M_27`, identical to R13 `OutcRand`)
projected from `c.1.2.2 27` (`A_27, H_27`) and `c.2 27` (`M_27` + 8 slot CFS masks). -/
noncomputable def shdU1OutcRndOf (c : ShdU1Coins) : OutcRand :=
  let s : Fin 28 := ⟨27, by decide⟩
  let ah27 : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩ := c.1.2.2 s
  let l227 := c.2 s
  { aMask := packSiteMaskQ ah27.1.1.2.1
    aProx := packProxMaskQ ah27.1.1.2.2
    aPads := packStdPadsQ ah27.1.1
    aSalts := extSalt ah27.2.1
    hMask := packSiteMaskQ ah27.1.2.2.2.1
    hProx := packProxMaskQ ah27.1.2.2.2.2
    hURaw := packHURawQ ah27.1.2
    hPads := packHPadsQ ah27.1.2
    hSalts := extSalt ah27.2.2
    mA := packSegMA s l227
    mBRe := l227.1.2.2.1 true
    mBIm := l227.1.2.2.1 false
    mURe := l227.1.2.2.2 true
    mUIm := l227.1.2.2.2 false
    mSalts := extSalt l227.2 }

/-! ## 3. 112-tree W16R2 leaf index (`ShdU1LeafId`), reader (`shdU1LeafSalt`), and updater (`shdU1CoinsSetLeaf`) -/

private def updFinU1 {n : ℕ} {α : Type} (f : Fin n → α) (j : Fin n) (a : α) : Fin n → α :=
  fun i => if i = j then a else f i

private theorem updFinU1_self {n : ℕ} {α : Type} (f : Fin n → α) (j : Fin n) (a : α) :
    updFinU1 f j a j = a := by
  unfold updFinU1; rw [ite_eq_left rfl]

private theorem updFinU1_ne {n : ℕ} {α : Type} (f : Fin n → α) {i j : Fin n} (hne : i ≠ j) (a : α) :
    updFinU1 f j a i = f i := by
  unfold updFinU1; rw [ite_eq_right hne]

private theorem updFinU1_eq_self {n : ℕ} {α : Type} (f : Fin n → α) (j : Fin n) :
    updFinU1 f j (f j) = f := by
  funext i; unfold updFinU1
  by_cases h : i = j
  · subst h; rw [ite_eq_left rfl]
  · rw [ite_eq_right h]

private theorem updFinU1_idem {n : ℕ} {α : Type} (f : Fin n → α) (j : Fin n) (a₁ a₂ : α) :
    updFinU1 (updFinU1 f j a₁) j a₂ = updFinU1 f j a₂ := by
  funext i; unfold updFinU1
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- Depth of segment `s`'s `A` and `H` Merkle trees in W16R2 (`14` for stages IN-C/OUT-C, `15` for 26 W16R2 blocks). -/
def shdU1AHDepth (s : Fin 28) : ℕ :=
  if s.val = 0 then 14 else if s.val = 27 then 14 else 15

/-- Depth of W16R2 Merkle tree `t : ShdTreeId` (`11`, `15`, `14/15`, `14/15`, `12`; reusing `ShdTreeId` verbatim). -/
def shdU1TreeDepthOf : ShdTreeId → ℕ
  | .te => 11
  | .bnd _ => 15
  | .a s => shdU1AHDepth s
  | .h s => shdU1AHDepth s
  | .m _ => 12

/-- Global leaf index `(t, j)` across all `2,770,944` leaves of all `112` W16R2 Merkle trees. -/
abbrev ShdU1LeafId : Type := Σ t : ShdTreeId, Fin (2 ^ shdU1TreeDepthOf t)

theorem shdU1L1_ah_A_salt_eq (s : Fin 28) :
    (shdU1_L1Spec.ah s).A.Salt = (Fin (2 ^ shdU1AHDepth s) → Dig) := by
  dsimp only [shdU1_L1Spec, shdU1AHDepth]
  by_cases h0 : s.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h27 : s.val = 27
    · rw [ite_eq_left h27, ite_eq_left h27]; rfl
    · rw [ite_eq_right h27, ite_eq_right h27]; rfl

theorem shdU1L1_ah_H_salt_eq (s : Fin 28) :
    (shdU1_L1Spec.ah s).H.Salt = (Fin (2 ^ shdU1AHDepth s) → Dig) := by
  dsimp only [shdU1_L1Spec, shdU1AHDepth]
  by_cases h0 : s.val = 0
  · rw [ite_eq_left h0, ite_eq_left h0]; rfl
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h27 : s.val = 27
    · rw [ite_eq_left h27, ite_eq_left h27]; rfl
    · rw [ite_eq_right h27, ite_eq_right h27]; rfl

/-- Definitional cast equivalence for segment `s`'s W16R2 `A`-tree salt vector. -/
def shdU1AHCastA (s : Fin 28) : (shdU1_L1Spec.ah s).A.Salt ≃ (Fin (2 ^ shdU1AHDepth s) → Dig) :=
  Equiv.cast (shdU1L1_ah_A_salt_eq s)

/-- Definitional cast equivalence for segment `s`'s W16R2 `H`-tree salt vector. -/
def shdU1AHCastH (s : Fin 28) : (shdU1_L1Spec.ah s).H.Salt ≃ (Fin (2 ^ shdU1AHDepth s) → Dig) :=
  Equiv.cast (shdU1L1_ah_H_salt_eq s)

/-- Read the unique uniform leaf salt of `(t, j) : ShdU1LeafId` from `c : ShdU1Coins`. -/
def shdU1LeafSalt (c : ShdU1Coins) : ShdU1LeafId → Dig
  | ⟨.te, j⟩ => c.1.1.2 j
  | ⟨.bnd k, j⟩ => (c.1.2.1 k).2 j
  | ⟨.a s, j⟩ => shdU1AHCastA s (c.1.2.2 s).2.1 j
  | ⟨.h s, j⟩ => shdU1AHCastH s (c.1.2.2 s).2.2 j
  | ⟨.m s, j⟩ => (c.2 s).2 j

/-- Overwrite ONLY leaf salt `id : ShdU1LeafId` in `c : ShdU1Coins` with `d : Dig`, leaving every
polynomial/mask/pad coin and every other leaf salt untouched. -/
def shdU1CoinsSetLeaf (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) : ShdU1Coins :=
  match id with
  | ⟨.te, j⟩ =>
      (((c.1.1.1, updFinU1 c.1.1.2 j d), c.1.2.1, c.1.2.2), c.2)
  | ⟨.bnd k, j⟩ =>
      ((c.1.1,
        fun k' =>
          if hk : k = k' then
            hk ▸ ((c.1.2.1 k).1, updFinU1 (c.1.2.1 k).2 j d)
          else c.1.2.1 k',
        c.1.2.2), c.2)
  | ⟨.a s, j⟩ =>
      ((c.1.1, c.1.2.1,
        fun s' =>
          if hs : s = s' then
            hs ▸ ((c.1.2.2 s).1, ((shdU1AHCastA s).symm (updFinU1 (shdU1AHCastA s (c.1.2.2 s).2.1) j d), (c.1.2.2 s).2.2))
          else c.1.2.2 s'), c.2)
  | ⟨.h s, j⟩ =>
      ((c.1.1, c.1.2.1,
        fun s' =>
          if hs : s = s' then
            hs ▸ ((c.1.2.2 s).1, ((c.1.2.2 s).2.1, (shdU1AHCastH s).symm (updFinU1 (shdU1AHCastH s (c.1.2.2 s).2.2) j d)))
          else c.1.2.2 s'), c.2)
  | ⟨.m s, j⟩ =>
      (c.1,
        fun s' =>
          if hs : s = s' then
            hs ▸ ((c.2 s).1, updFinU1 (c.2 s).2 j d)
          else c.2 s')

theorem shdU1LeafSalt_setLeaf_self (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) :
    shdU1LeafSalt (shdU1CoinsSetLeaf c id d) id = d := by
  rcases id with ⟨t, j⟩
  cases t with
  | te => exact updFinU1_self c.1.1.2 j d
  | bnd k =>
    change (if hk : k = k then hk ▸ ((c.1.2.1 k).1, updFinU1 (c.1.2.1 k).2 j d) else c.1.2.1 k).2 j = d
    rw [dite_eq_left rfl]; exact updFinU1_self _ j d
  | a s =>
    change shdU1AHCastA s (if hs : s = s then
      hs ▸ ((c.1.2.2 s).1, ((shdU1AHCastA s).symm (updFinU1 (shdU1AHCastA s (c.1.2.2 s).2.1) j d), (c.1.2.2 s).2.2))
      else c.1.2.2 s).2.1 j = d
    rw [dite_eq_left rfl, Equiv.apply_symm_apply]; exact updFinU1_self _ j d
  | h s =>
    change shdU1AHCastH s (if hs : s = s then
      hs ▸ ((c.1.2.2 s).1, ((c.1.2.2 s).2.1, (shdU1AHCastH s).symm (updFinU1 (shdU1AHCastH s (c.1.2.2 s).2.2) j d)))
      else c.1.2.2 s).2.2 j = d
    rw [dite_eq_left rfl, Equiv.apply_symm_apply]; exact updFinU1_self _ j d
  | m s =>
    change (if hs : s = s then hs ▸ ((c.2 s).1, updFinU1 (c.2 s).2 j d) else c.2 s).2 j = d
    rw [dite_eq_left rfl]; exact updFinU1_self _ j d

theorem shdU1LeafSalt_setLeaf_ne (c : ShdU1Coins) {id₁ id₂ : ShdU1LeafId} (hne : id₁ ≠ id₂) (d : Dig) :
    shdU1LeafSalt (shdU1CoinsSetLeaf c id₂ d) id₁ = shdU1LeafSalt c id₁ := by
  rcases id₁ with ⟨t₁, j₁⟩
  rcases id₂ with ⟨t₂, j₂⟩
  cases t₁ <;> cases t₂
  · have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    exact updFinU1_ne c.1.1.2 hj d
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i k₁ k₂
    change (if hk : k₂ = k₁ then hk ▸ ((c.1.2.1 k₂).1, updFinU1 (c.1.2.1 k₂).2 j₂ d) else c.1.2.1 k₁).2 j₁ = (c.1.2.1 k₁).2 j₁
    by_cases hk : k₂ = k₁
    · subst hk
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      rw [dite_eq_left rfl]; exact updFinU1_ne _ hj d
    · rw [dite_eq_right hk]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i s₁ s₂
    change shdU1AHCastA s₁ (if hs : s₂ = s₁ then
      hs ▸ ((c.1.2.2 s₂).1, ((shdU1AHCastA s₂).symm (updFinU1 (shdU1AHCastA s₂ (c.1.2.2 s₂).2.1) j₂ d), (c.1.2.2 s₂).2.2))
      else c.1.2.2 s₁).2.1 j₁ = shdU1AHCastA s₁ (c.1.2.2 s₁).2.1 j₁
    by_cases hs : s₂ = s₁
    · subst hs
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      rw [dite_eq_left rfl, Equiv.apply_symm_apply]; exact updFinU1_ne _ hj d
    · rw [dite_eq_right hs]
  · rename_i s₁ s₂
    change shdU1AHCastA s₁ (if hs : s₂ = s₁ then
      hs ▸ ((c.1.2.2 s₂).1, ((c.1.2.2 s₂).2.1, (shdU1AHCastH s₂).symm (updFinU1 (shdU1AHCastH s₂ (c.1.2.2 s₂).2.2) j₂ d)))
      else c.1.2.2 s₁).2.1 j₁ = shdU1AHCastA s₁ (c.1.2.2 s₁).2.1 j₁
    by_cases hs : s₂ = s₁
    · subst hs; rw [dite_eq_left rfl]
    · rw [dite_eq_right hs]
  · rfl
  · rfl
  · rfl
  · rename_i s₁ s₂
    change shdU1AHCastH s₁ (if hs : s₂ = s₁ then
      hs ▸ ((c.1.2.2 s₂).1, ((shdU1AHCastA s₂).symm (updFinU1 (shdU1AHCastA s₂ (c.1.2.2 s₂).2.1) j₂ d), (c.1.2.2 s₂).2.2))
      else c.1.2.2 s₁).2.2 j₁ = shdU1AHCastH s₁ (c.1.2.2 s₁).2.2 j₁
    by_cases hs : s₂ = s₁
    · subst hs; rw [dite_eq_left rfl]
    · rw [dite_eq_right hs]
  · rename_i s₁ s₂
    change shdU1AHCastH s₁ (if hs : s₂ = s₁ then
      hs ▸ ((c.1.2.2 s₂).1, ((c.1.2.2 s₂).2.1, (shdU1AHCastH s₂).symm (updFinU1 (shdU1AHCastH s₂ (c.1.2.2 s₂).2.2) j₂ d)))
      else c.1.2.2 s₁).2.2 j₁ = shdU1AHCastH s₁ (c.1.2.2 s₁).2.2 j₁
    by_cases hs : s₂ = s₁
    · subst hs
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      rw [dite_eq_left rfl, Equiv.apply_symm_apply]; exact updFinU1_ne _ hj d
    · rw [dite_eq_right hs]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i s₁ s₂
    change (if hs : s₂ = s₁ then hs ▸ ((c.2 s₂).1, updFinU1 (c.2 s₂).2 j₂ d) else c.2 s₁).2 j₁ = (c.2 s₁).2 j₁
    by_cases hs : s₂ = s₁
    · subst hs
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      rw [dite_eq_left rfl]; exact updFinU1_ne _ hj d
    · rw [dite_eq_right hs]

theorem shdU1CoinsSetLeaf_self (c : ShdU1Coins) (id : ShdU1LeafId) :
    shdU1CoinsSetLeaf c id (shdU1LeafSalt c id) = c := by
  rcases c with ⟨⟨⟨te1, te2⟩, bnd, ah⟩, l2⟩
  rcases id with ⟨t, j⟩
  cases t with
  | te =>
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    exact updFinU1_eq_self te2 j
  | bnd k =>
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext k'
    change (if hk : k = k' then hk ▸ ((bnd k).1, updFinU1 (bnd k).2 j ((bnd k).2 j)) else bnd k') = bnd k'
    by_cases hk : k = k'
    · subst hk; rw [dite_eq_left rfl]; exact Prod.ext rfl (updFinU1_eq_self (bnd k).2 j)
    · rw [dite_eq_right hk]
  | a s =>
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    funext s'
    change (if hs : s = s' then
      hs ▸ ((ah s).1, ((shdU1AHCastA s).symm (updFinU1 (shdU1AHCastA s (ah s).2.1) j (shdU1AHCastA s (ah s).2.1 j)), (ah s).2.2))
      else ah s') = ah s'
    by_cases hs : s = s'
    · subst hs; rw [dite_eq_left rfl]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      have h : updFinU1 (shdU1AHCastA s (ah s).2.1) j (shdU1AHCastA s (ah s).2.1 j) = shdU1AHCastA s (ah s).2.1 :=
        updFinU1_eq_self (shdU1AHCastA s (ah s).2.1) j
      rw [h, Equiv.symm_apply_apply]
    · rw [dite_eq_right hs]
  | h s =>
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    funext s'
    change (if hs : s = s' then
      hs ▸ ((ah s).1, ((ah s).2.1, (shdU1AHCastH s).symm (updFinU1 (shdU1AHCastH s (ah s).2.2) j (shdU1AHCastH s (ah s).2.2 j))))
      else ah s') = ah s'
    by_cases hs : s = s'
    · subst hs; rw [dite_eq_left rfl]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have h : updFinU1 (shdU1AHCastH s (ah s).2.2) j (shdU1AHCastH s (ah s).2.2 j) = shdU1AHCastH s (ah s).2.2 :=
        updFinU1_eq_self (shdU1AHCastH s (ah s).2.2) j
      rw [h, Equiv.symm_apply_apply]
    · rw [dite_eq_right hs]
  | m s =>
    refine Prod.ext rfl ?_
    funext s'
    change (if hs : s = s' then hs ▸ ((l2 s).1, updFinU1 (l2 s).2 j ((l2 s).2 j)) else l2 s') = l2 s'
    by_cases hs : s = s'
    · subst hs; rw [dite_eq_left rfl]; exact Prod.ext rfl (updFinU1_eq_self (l2 s).2 j)
    · rw [dite_eq_right hs]

theorem shdU1CoinsSetLeaf_idem (c : ShdU1Coins) (id : ShdU1LeafId) (d₁ d₂ : Dig) :
    shdU1CoinsSetLeaf (shdU1CoinsSetLeaf c id d₁) id d₂ = shdU1CoinsSetLeaf c id d₂ := by
  rcases c with ⟨⟨⟨te1, te2⟩, bnd, ah⟩, l2⟩
  rcases id with ⟨t, j⟩
  cases t with
  | te =>
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    exact updFinU1_idem te2 j d₁ d₂
  | bnd k =>
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
    funext k'
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hk : k = k'
    · subst hk
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl]
      exact Prod.ext rfl (updFinU1_idem (bnd k).2 j d₁ d₂)
    · rw [dite_eq_right hk, dite_eq_right hk, dite_eq_right hk]
  | a s =>
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    funext s'
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hs : s = s'
    · subst hs
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl, Equiv.apply_symm_apply]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      exact congrArg (shdU1AHCastA s).symm (updFinU1_idem (shdU1AHCastA s (ah s).2.1) j d₁ d₂)
    · rw [dite_eq_right hs, dite_eq_right hs, dite_eq_right hs]
  | h s =>
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    funext s'
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hs : s = s'
    · subst hs
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl, Equiv.apply_symm_apply]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact congrArg (shdU1AHCastH s).symm (updFinU1_idem (shdU1AHCastH s (ah s).2.2) j d₁ d₂)
    · rw [dite_eq_right hs, dite_eq_right hs, dite_eq_right hs]
  | m s =>
    refine Prod.ext rfl ?_
    funext s'
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hs : s = s'
    · subst hs
      rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl]
      exact Prod.ext rfl (updFinU1_idem (l2 s).2 j d₁ d₂)
    · rw [dite_eq_right hs, dite_eq_right hs, dite_eq_right hs]

/-! ## 4. Non-salt invariance & exact salt-projection matching under `shdU1CoinsSetLeaf` -/

theorem shdU1CoinsSetLeaf_te_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) :
    (shdU1CoinsSetLeaf c id d).1.1.1 = c.1.1.1 := by
  rcases id with ⟨t, j⟩; cases t <;> rfl

theorem shdU1CoinsSetLeaf_bnd_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (k : Fin 27) :
    ((shdU1CoinsSetLeaf c id d).1.2.1 k).1 = (c.1.2.1 k).1 := by
  rcases id with ⟨t, j⟩
  cases t with
  | bnd k₀ =>
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hk : k₀ = k
    · subst hk; rw [dite_eq_left rfl]
    · rw [dite_eq_right hk]
  | _ => rfl

theorem shdU1CoinsSetLeaf_ah_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (s : Fin 28) :
    ((shdU1CoinsSetLeaf c id d).1.2.2 s).1 = (c.1.2.2 s).1 := by
  rcases id with ⟨t, j⟩
  cases t with
  | a s₀ =>
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hs : s₀ = s
    · subst hs; rw [dite_eq_left rfl]
    · rw [dite_eq_right hs]
  | h s₀ =>
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hs : s₀ = s
    · subst hs; rw [dite_eq_left rfl]
    · rw [dite_eq_right hs]
  | _ => rfl

theorem shdU1CoinsSetLeaf_l2_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (s : Fin 28) :
    ((shdU1CoinsSetLeaf c id d).2 s).1 = (c.2 s).1 := by
  rcases id with ⟨t, j⟩
  cases t with
  | m s₀ =>
    dsimp only [shdU1CoinsSetLeaf]
    by_cases hs : s₀ = s
    · subst hs; rw [dite_eq_left rfl]
    · rw [dite_eq_right hs]
  | _ => rfl

private theorem eqRec_ah_fst_eq_u1 {P₁ P₂ : PcsAHSpec} (hP : P₁ = P₂) (x y : PcsAHCoins GF P₁)
    (h1 : x.1 = y.1) : (hP ▸ x : PcsAHCoins GF P₂).1 = (hP ▸ y : PcsAHCoins GF P₂).1 := by
  subst hP; exact h1

/-- `shdU1CoinsSetLeaf` leaves ALL non-salt fields (`msgs`, `pads`, `paths`) of `shdU1EpBase` untouched. -/
theorem shdU1EpBase_setLeaf_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) :
    (shdU1EpBase (shdU1CoinsSetLeaf c id d)).msgs = (shdU1EpBase c).msgs
      ∧ (shdU1EpBase (shdU1CoinsSetLeaf c id d)).pads = (shdU1EpBase c).pads
      ∧ (shdU1EpBase (shdU1CoinsSetLeaf c id d)).paths = (shdU1EpBase c).paths := by
  refine ⟨?_, ?_, rfl⟩
  · funext r col; simp only [shdU1EpBase, shdU1CoinsSetLeaf_te_poly]
  · funext r p; simp only [shdU1EpBase, shdU1CoinsSetLeaf_te_poly]

/-- `shdU1CoinsSetLeaf` leaves `shdP_epTable`'s `.rows` and `.cols` untouched. -/
theorem shdU1EpTable_setLeaf_rows_cols {Hdr : Type} (tag : MTag) (x : shieldS0.Tok → ℕ)
    (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) :
    (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase (shdU1CoinsSetLeaf c id d))).rows
        = (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)).rows
      ∧ (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase (shdU1CoinsSetLeaf c id d))).cols
        = (shdP_epTable (Hdr := Hdr) tag x (shdU1EpBase c)).cols := by
  obtain ⟨hm, hp, _⟩ := shdU1EpBase_setLeaf_poly c id d
  refine ⟨?_, ?_⟩
  · unfold shdP_epTable epxMsg; dsimp only; rw [hm, hp]
  · funext j
    unfold shdP_epTable shdP_cin PlaneCommit.column PlaneCommit.word epTokenCommit epPlaneCommit epxMsg
    dsimp only; rw [hm, hp]

/-- `shdU1CoinsSetLeaf` leaves ALL non-salt fields (`bMask`, `bProx`, `bPads`) of `shdU1BndRndOf` untouched. -/
theorem shdU1BndRndOf_setLeaf_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (k : Fin 27) :
    (shdU1BndRndOf (shdU1CoinsSetLeaf c id d) k).bMask = (shdU1BndRndOf c k).bMask
      ∧ (shdU1BndRndOf (shdU1CoinsSetLeaf c id d) k).bProx = (shdU1BndRndOf c k).bProx
      ∧ (shdU1BndRndOf (shdU1CoinsSetLeaf c id d) k).bPads = (shdU1BndRndOf c k).bPads := by
  have h1 := shdU1CoinsSetLeaf_bnd_poly c id d k
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [shdU1BndRndOf, h1]; try rfl)

/-- `shdU1CoinsSetLeaf` leaves ALL non-salt polynomial/mask/pad/M/HU fields of `shdU1IncRndOf` untouched. -/
theorem shdU1IncRndOf_setLeaf_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) :
    (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).aMask = (shdU1IncRndOf c).aMask
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).aProx = (shdU1IncRndOf c).aProx
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).aPads = (shdU1IncRndOf c).aPads
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).hMask = (shdU1IncRndOf c).hMask
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).hProx = (shdU1IncRndOf c).hProx
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).hURaw = (shdU1IncRndOf c).hURaw
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).hPads = (shdU1IncRndOf c).hPads
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).bMask = (shdU1IncRndOf c).bMask
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).bProx = (shdU1IncRndOf c).bProx
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).bPads = (shdU1IncRndOf c).bPads
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).mA = (shdU1IncRndOf c).mA
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).mBRe = (shdU1IncRndOf c).mBRe
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).mBIm = (shdU1IncRndOf c).mBIm
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).mURe = (shdU1IncRndOf c).mURe
      ∧ (shdU1IncRndOf (shdU1CoinsSetLeaf c id d)).mUIm = (shdU1IncRndOf c).mUIm := by
  have hah := shdU1CoinsSetLeaf_ah_poly c id d ⟨0, by decide⟩
  have hb := shdU1BndRndOf_setLeaf_poly c id d ⟨0, by decide⟩
  have hl2 := shdU1CoinsSetLeaf_l2_poly c id d ⟨0, by decide⟩
  have hmA : packSegMA ⟨0, by decide⟩ ((shdU1CoinsSetLeaf c id d).2 ⟨0, by decide⟩)
      = packSegMA ⟨0, by decide⟩ (c.2 ⟨0, by decide⟩) := by
    funext t j; unfold packSegMA; rw [hl2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hb.1, hb.2.1, hb.2.2, hmA, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [shdU1IncRndOf, hah, hl2]; try rfl)

/-- `shdU1CoinsSetLeaf` leaves ALL non-salt polynomial/mask/pad/M/HU/bnd fields of `shdU1BlkRndOf` untouched. -/
theorem shdU1BlkRndOf_setLeaf_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) (k : Fin 26) :
    (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).aMask = (shdU1BlkRndOf c k).aMask
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).aProx = (shdU1BlkRndOf c k).aProx
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).aPads = (shdU1BlkRndOf c k).aPads
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).hMask = (shdU1BlkRndOf c k).hMask
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).hProx = (shdU1BlkRndOf c k).hProx
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).hURaw = (shdU1BlkRndOf c k).hURaw
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).hPads = (shdU1BlkRndOf c k).hPads
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).mA = (shdU1BlkRndOf c k).mA
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).mBRe = (shdU1BlkRndOf c k).mBRe
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).mBIm = (shdU1BlkRndOf c k).mBIm
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).mURe = (shdU1BlkRndOf c k).mURe
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).mUIm = (shdU1BlkRndOf c k).mUIm
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).bnd.bMask = (shdU1BlkRndOf c k).bnd.bMask
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).bnd.bProx = (shdU1BlkRndOf c k).bnd.bProx
      ∧ (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).bnd.bPads = (shdU1BlkRndOf c k).bnd.bPads := by
  have hah0 := shdU1CoinsSetLeaf_ah_poly c id d ⟨k.val + 1, by omega⟩
  have hahCast : ∀ hP : shdU1_L1Spec.ah ⟨k.val + 1, by omega⟩ = ⟨shdU1_blkASpec, shdU1_blkHSpec⟩,
      (hP ▸ (shdU1CoinsSetLeaf c id d).1.2.2 ⟨k.val + 1, by omega⟩ : PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩).1
        = (hP ▸ c.1.2.2 ⟨k.val + 1, by omega⟩ : PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩).1 :=
    fun hP => eqRec_ah_fst_eq_u1 hP _ _ hah0
  have hl2 := shdU1CoinsSetLeaf_l2_poly c id d ⟨k.val + 1, by omega⟩
  have hmA : (shdU1BlkRndOf (shdU1CoinsSetLeaf c id d) k).mA = (shdU1BlkRndOf c k).mA := by
    funext t j; unfold shdU1BlkRndOf packSegMA; dsimp only; rw [hl2]
  have hb := shdU1BndRndOf_setLeaf_poly c id d ⟨k.val + 1, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmA, ?_, ?_, ?_, ?_, hb.1, hb.2.1, hb.2.2⟩ <;>
    (simp only [shdU1BlkRndOf, hahCast, hl2]; try rfl)

/-- `shdU1CoinsSetLeaf` leaves ALL non-salt polynomial/mask/pad/M/HU fields of `shdU1OutcRndOf` untouched. -/
theorem shdU1OutcRndOf_setLeaf_poly (c : ShdU1Coins) (id : ShdU1LeafId) (d : Dig) :
    (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).aMask = (shdU1OutcRndOf c).aMask
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).aProx = (shdU1OutcRndOf c).aProx
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).aPads = (shdU1OutcRndOf c).aPads
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).hMask = (shdU1OutcRndOf c).hMask
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).hProx = (shdU1OutcRndOf c).hProx
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).hURaw = (shdU1OutcRndOf c).hURaw
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).hPads = (shdU1OutcRndOf c).hPads
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).mA = (shdU1OutcRndOf c).mA
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).mBRe = (shdU1OutcRndOf c).mBRe
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).mBIm = (shdU1OutcRndOf c).mBIm
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).mURe = (shdU1OutcRndOf c).mURe
      ∧ (shdU1OutcRndOf (shdU1CoinsSetLeaf c id d)).mUIm = (shdU1OutcRndOf c).mUIm := by
  have hah := shdU1CoinsSetLeaf_ah_poly c id d ⟨27, by decide⟩
  have hl2 := shdU1CoinsSetLeaf_l2_poly c id d ⟨27, by decide⟩
  have hmA : packSegMA ⟨27, by decide⟩ ((shdU1CoinsSetLeaf c id d).2 ⟨27, by decide⟩)
      = packSegMA ⟨27, by decide⟩ (c.2 ⟨27, by decide⟩) := by
    funext t j; unfold packSegMA; rw [hl2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hmA, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [shdU1OutcRndOf, hah, hl2]; try rfl)

/-! ### Exact projection-to-`shdU1LeafSalt` matching (single-leaf change across all 112 trees) -/

theorem shdU1EpBase_salts_eq_leafSalt (c : ShdU1Coins) (j : Fin (2 ^ 11)) :
    (shdU1EpBase c).salts j = shdU1LeafSalt c ⟨.te, j⟩ := rfl

theorem shdU1BndRndOf_bSalts_eq_leafSalt (c : ShdU1Coins) (k : Fin 27) (j : Fin (2 ^ 15)) :
    (shdU1BndRndOf c k).bSalts j.val = shdU1LeafSalt c ⟨.bnd k, j⟩ :=
  extSalt_lt (c.1.2.1 k).2 j.isLt

theorem shdU1IncRndOf_bSalts_eq_leafSalt (c : ShdU1Coins) (j : Fin (2 ^ 15)) :
    (shdU1IncRndOf c).bSalts j.val = shdU1LeafSalt c ⟨.bnd ⟨0, by decide⟩, j⟩ :=
  shdU1BndRndOf_bSalts_eq_leafSalt c ⟨0, by decide⟩ j

theorem shdU1IncRndOf_mSalts_eq_leafSalt (c : ShdU1Coins) (j : Fin (2 ^ 12)) :
    (shdU1IncRndOf c).mSalts j.val = shdU1LeafSalt c ⟨.m ⟨0, by decide⟩, j⟩ :=
  extSalt_lt (c.2 ⟨0, by decide⟩).2 j.isLt

theorem shdU1BlkRndOf_mSalts_eq_leafSalt (c : ShdU1Coins) (k : Fin 26) (j : Fin (2 ^ 12)) :
    (shdU1BlkRndOf c k).mSalts j.val = shdU1LeafSalt c ⟨.m ⟨k.val + 1, by omega⟩, j⟩ :=
  extSalt_lt (c.2 ⟨k.val + 1, by omega⟩).2 j.isLt

theorem shdU1OutcRndOf_mSalts_eq_leafSalt (c : ShdU1Coins) (j : Fin (2 ^ 12)) :
    (shdU1OutcRndOf c).mSalts j.val = shdU1LeafSalt c ⟨.m ⟨27, by decide⟩, j⟩ :=
  extSalt_lt (c.2 ⟨27, by decide⟩).2 j.isLt

/-- Salt-matching lemma for Stage `IN-C` (`A_0` and `H_0`, depth `14`). -/
theorem shdU1IncSalts_eq_leafSalt (c : ShdU1Coins) :
    let s : Fin 28 := ⟨0, by decide⟩
    have hdA : shdU1TreeDepthOf (.a s) = 14 := rfl
    have hdH : shdU1TreeDepthOf (.h s) = 14 := rfl
    (∀ j : Fin (2 ^ 14), (shdU1IncRndOf c).aSalts j.val = shdU1LeafSalt c ⟨.a s, Fin.cast (by rw [hdA]) j⟩)
      ∧ (∀ j : Fin (2 ^ 14), (shdU1IncRndOf c).hSalts j.val = shdU1LeafSalt c ⟨.h s, Fin.cast (by rw [hdH]) j⟩) := by
  intro s hdA hdH
  have haux : ∀ (P : PcsAHSpec) (d : ℕ) (hP : P = ⟨shdP_incASpec, shdP_incHSpec⟩) (hd : d = 14)
      (hS_A : P.A.Salt = (Fin (2 ^ d) → Dig)) (hS_H : P.H.Salt = (Fin (2 ^ d) → Dig))
      (x : PcsAHCoins GF P) (j : Fin (2 ^ 14)),
      extSalt (hP ▸ x : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩).2.1 j.val
        = Equiv.cast hS_A x.2.1 (Fin.cast (by rw [hd]) j)
      ∧ extSalt (hP ▸ x : PcsAHCoins GF ⟨shdP_incASpec, shdP_incHSpec⟩).2.2 j.val
        = Equiv.cast hS_H x.2.2 (Fin.cast (by rw [hd]) j) := by
    intro P d hP hd hS_A hS_H x j
    subst hP; subst hd
    exact ⟨extSalt_lt x.2.1 j.isLt, extSalt_lt x.2.2 j.isLt⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · exact (haux (shdU1_L1Spec.ah s) (shdU1AHDepth s) rfl rfl (shdU1L1_ah_A_salt_eq s) (shdU1L1_ah_H_salt_eq s) (c.1.2.2 s) j).1
  · exact (haux (shdU1_L1Spec.ah s) (shdU1AHDepth s) rfl rfl (shdU1L1_ah_A_salt_eq s) (shdU1L1_ah_H_salt_eq s) (c.1.2.2 s) j).2

/-- Salt-matching lemma for interior W16R2 block `k : Fin 26` (`A_{k+1}` and `H_{k+1}`, depth `15`), avoiding `eqRec`. -/
theorem shdU1BlkSalts_eq_leafSalt (c : ShdU1Coins) (k : Fin 26) :
    let s : Fin 28 := ⟨k.val + 1, by omega⟩
    have hdA : shdU1TreeDepthOf (.a s) = 15 := by
      unfold shdU1TreeDepthOf shdU1AHDepth; dsimp only [s]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hdH : shdU1TreeDepthOf (.h s) = 15 := hdA
    (∀ j : Fin (2 ^ 15), (shdU1BlkRndOf c k).aSalts j.val = shdU1LeafSalt c ⟨.a s, Fin.cast (by rw [hdA]) j⟩)
      ∧ (∀ j : Fin (2 ^ 15), (shdU1BlkRndOf c k).hSalts j.val = shdU1LeafSalt c ⟨.h s, Fin.cast (by rw [hdH]) j⟩) := by
  intro s hdA hdH
  have hah : shdU1_L1Spec.ah s = ⟨shdU1_blkASpec, shdU1_blkHSpec⟩ := by
    dsimp only [shdU1_L1Spec, s]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hdep : shdU1AHDepth s = 15 := hdA
  have haux : ∀ (P : PcsAHSpec) (d : ℕ) (hP : P = ⟨shdU1_blkASpec, shdU1_blkHSpec⟩) (hd : d = 15)
      (hS_A : P.A.Salt = (Fin (2 ^ d) → Dig)) (hS_H : P.H.Salt = (Fin (2 ^ d) → Dig))
      (x : PcsAHCoins GF P) (j : Fin (2 ^ 15)),
      extSalt (hP ▸ x : PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩).2.1 j.val
        = Equiv.cast hS_A x.2.1 (Fin.cast (by rw [hd]) j)
      ∧ extSalt (hP ▸ x : PcsAHCoins GF ⟨shdU1_blkASpec, shdU1_blkHSpec⟩).2.2 j.val
        = Equiv.cast hS_H x.2.2 (Fin.cast (by rw [hd]) j) := by
    intro P d hP hd hS_A hS_H x j
    subst hP; subst hd
    exact ⟨extSalt_lt x.2.1 j.isLt, extSalt_lt x.2.2 j.isLt⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · exact (haux (shdU1_L1Spec.ah s) (shdU1AHDepth s) hah hdep (shdU1L1_ah_A_salt_eq s) (shdU1L1_ah_H_salt_eq s) (c.1.2.2 s) j).1
  · exact (haux (shdU1_L1Spec.ah s) (shdU1AHDepth s) hah hdep (shdU1L1_ah_A_salt_eq s) (shdU1L1_ah_H_salt_eq s) (c.1.2.2 s) j).2

/-- Salt-matching lemma for Stage `OUT-C` (`A_27` and `H_27`, depth `14`). -/
theorem shdU1OutcSalts_eq_leafSalt (c : ShdU1Coins) :
    let s : Fin 28 := ⟨27, by decide⟩
    have hdA : shdU1TreeDepthOf (.a s) = 14 := rfl
    have hdH : shdU1TreeDepthOf (.h s) = 14 := rfl
    (∀ j : Fin (2 ^ 14), (shdU1OutcRndOf c).aSalts j.val = shdU1LeafSalt c ⟨.a s, Fin.cast (by rw [hdA]) j⟩)
      ∧ (∀ j : Fin (2 ^ 14), (shdU1OutcRndOf c).hSalts j.val = shdU1LeafSalt c ⟨.h s, Fin.cast (by rw [hdH]) j⟩) := by
  intro s hdA hdH
  have haux : ∀ (P : PcsAHSpec) (d : ℕ) (hP : P = ⟨shdP_outcASpec, shdP_outcHSpec⟩) (hd : d = 14)
      (hS_A : P.A.Salt = (Fin (2 ^ d) → Dig)) (hS_H : P.H.Salt = (Fin (2 ^ d) → Dig))
      (x : PcsAHCoins GF P) (j : Fin (2 ^ 14)),
      extSalt (hP ▸ x : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩).2.1 j.val
        = Equiv.cast hS_A x.2.1 (Fin.cast (by rw [hd]) j)
      ∧ extSalt (hP ▸ x : PcsAHCoins GF ⟨shdP_outcASpec, shdP_outcHSpec⟩).2.2 j.val
        = Equiv.cast hS_H x.2.2 (Fin.cast (by rw [hd]) j) := by
    intro P d hP hd hS_A hS_H x j
    subst hP; subst hd
    exact ⟨extSalt_lt x.2.1 j.isLt, extSalt_lt x.2.2 j.isLt⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · exact (haux (shdU1_L1Spec.ah s) (shdU1AHDepth s) rfl rfl (shdU1L1_ah_A_salt_eq s) (shdU1L1_ah_H_salt_eq s) (c.1.2.2 s) j).1
  · exact (haux (shdU1_L1Spec.ah s) (shdU1AHDepth s) rfl rfl (shdU1L1_ah_A_salt_eq s) (shdU1L1_ah_H_salt_eq s) (c.1.2.2 s) j).2

/-! ## 5. Combinatorial 112-tree leaf freshness, pairwise collision, and conditional hidden-leaf bounds -/

section AbstractCoordBoundsU1

open Classical in
private theorem freshCoordU1_card {C Id Q : Type} [Fintype C] [DecidableEq Q] {k : ℕ}
    (rd : C → Id → Dig) (upd : C → Id → Dig → C)
    (hrd_self : ∀ c id d, rd (upd c id d) id = d)
    (hupd_self : ∀ c id, upd c id (rd c id) = c)
    (hupd_idem : ∀ c id d₁ d₂, upd (upd c id d₁) id d₂ = upd c id d₂)
    (P : C × (Fin k → Dig) → Q) (id : Id) (g : Q → Dig)
    (hg : ∀ s, g (P s) = rd s.1 id) (z : Q) :
    2 ^ 256 * (univ.filter (fun s : C × (Fin k → Dig) => P s = z)).card
      ≤ Fintype.card (C × (Fin k → Dig)) := by
  let f : Dig × {s : C × (Fin k → Dig) // P s = z} → C × (Fin k → Dig) :=
    fun p => (upd p.2.1.1 id p.1, p.2.1.2)
  have hf : Function.Injective f := by
    intro p p' heq
    have hc : upd p.2.1.1 id p.1 = upd p'.2.1.1 id p'.1 := (Prod.mk.inj heq).1
    have hv : p.2.1.2 = p'.2.1.2 := (Prod.mk.inj heq).2
    have hd : p.1 = p'.1 := by
      have h := congrArg (fun c => rd c id) hc
      rwa [hrd_self, hrd_self] at h
    have hs1 : rd p.2.1.1 id = g z := by rw [← hg p.2.1, p.2.2]
    have hs2 : rd p'.2.1.1 id = g z := by rw [← hg p'.2.1, p'.2.2]
    have hc' : p.2.1.1 = p'.2.1.1 := by
      calc p.2.1.1 = upd p.2.1.1 id (rd p.2.1.1 id) := (hupd_self p.2.1.1 id).symm
        _ = upd (upd p.2.1.1 id p.1) id (g z) := by rw [hs1, hupd_idem]
        _ = upd (upd p'.2.1.1 id p'.1) id (g z) := by rw [hc]
        _ = upd p'.2.1.1 id (rd p'.2.1.1 id) := by rw [hupd_idem, hs2]
        _ = p'.2.1.1 := hupd_self p'.2.1.1 id
    exact Prod.ext hd (Subtype.ext (Prod.ext hc' hv))
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, card_dig_eq, Fintype.card_subtype] at hle
  simpa [Finset.filter_congr_decidable] using hle

open Classical in
private theorem coll_pair_twoCoordsU1_card {C Id Q : Type} [Fintype C] [DecidableEq Q] {k : ℕ}
    (rd : C → Id → Dig) (upd : C → Id → Dig → C)
    (hrd_self : ∀ c id d, rd (upd c id d) id = d)
    (hrd_ne : ∀ c {id₁ id₂}, id₁ ≠ id₂ → ∀ d, rd (upd c id₂ d) id₁ = rd c id₁)
    (hupd_self : ∀ c id, upd c id (rd c id) = c)
    (hupd_idem : ∀ c id d₁ d₂, upd (upd c id d₁) id d₂ = upd c id d₂)
    (pts : C × (Fin k → Dig) → Fin k → Q) {i j : Fin k} {id₁ id₂ : Id} (hne : id₁ ≠ id₂)
    (g : Q → Dig) (hg₁ : ∀ s, g (pts s i) = rd s.1 id₁) (hg₂ : ∀ s, g (pts s j) = rd s.1 id₂) :
    2 ^ 256 * (univ.filter (fun s : C × (Fin k → Dig) => pts s i = pts s j)).card
      ≤ Fintype.card (C × (Fin k → Dig)) := by
  let f : Dig × {s : C × (Fin k → Dig) // pts s i = pts s j} → C × (Fin k → Dig) :=
    fun p => (upd p.2.1.1 id₂ p.1, p.2.1.2)
  have hf : Function.Injective f := by
    intro p p' heq
    have hc : upd p.2.1.1 id₂ p.1 = upd p'.2.1.1 id₂ p'.1 := (Prod.mk.inj heq).1
    have hv : p.2.1.2 = p'.2.1.2 := (Prod.mk.inj heq).2
    have hd : p.1 = p'.1 := by
      have h := congrArg (fun c => rd c id₂) hc
      rwa [hrd_self, hrd_self] at h
    have hs1 : rd p.2.1.1 id₁ = rd p'.2.1.1 id₁ := by
      have h := congrArg (fun c => rd c id₁) hc
      rwa [hrd_ne _ hne, hrd_ne _ hne] at h
    have hs2p : rd p.2.1.1 id₂ = rd p.2.1.1 id₁ := by rw [← hg₂ p.2.1, ← hg₁ p.2.1, p.2.2]
    have hs2p' : rd p'.2.1.1 id₂ = rd p'.2.1.1 id₁ := by rw [← hg₂ p'.2.1, ← hg₁ p'.2.1, p'.2.2]
    have hc' : p.2.1.1 = p'.2.1.1 := by
      calc p.2.1.1 = upd p.2.1.1 id₂ (rd p.2.1.1 id₂) := (hupd_self p.2.1.1 id₂).symm
        _ = upd (upd p.2.1.1 id₂ p.1) id₂ (rd p.2.1.1 id₁) := by rw [hs2p, hupd_idem]
        _ = upd (upd p'.2.1.1 id₂ p'.1) id₂ (rd p'.2.1.1 id₁) := by rw [hc, hs1]
        _ = upd p'.2.1.1 id₂ (rd p'.2.1.1 id₂) := by rw [hupd_idem, hs2p']
        _ = p'.2.1.1 := hupd_self p'.2.1.1 id₂
    exact Prod.ext hd (Subtype.ext (Prod.ext hc' hv))
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, card_dig_eq, Fintype.card_subtype] at hle
  simpa [Finset.filter_congr_decidable] using hle

open Classical in
private theorem cond_freshCoordU1_card {C Id Q Out : Type} [Fintype C] [DecidableEq Q]
    (rd : C → Id → Dig) (upd : C → Id → Dig → C)
    (hrd_self : ∀ c id d, rd (upd c id d) id = d)
    (hupd_self : ∀ c id, upd c id (rd c id) = c)
    (hupd_idem : ∀ c id d₁ d₂, upd (upd c id d₁) id d₂ = upd c id d₂)
    (id : Id) (out : C → Out) (hout : ∀ c d, out (upd c id d) = out c)
    (pts : C → Q) (g : Q → Dig) (hg : ∀ c, g (pts c) = rd c id) (o : Out) (z : Q) :
    2 ^ 256 * (univ.filter (fun c : C => out c = o ∧ pts c = z)).card
      ≤ (univ.filter (fun c : C => out c = o)).card := by
  let f : Dig × {c : C // out c = o ∧ pts c = z} → {c : C // out c = o} :=
    fun p => ⟨upd p.2.1 id p.1, by rw [hout]; exact p.2.2.1⟩
  have hf : Function.Injective f := by
    intro p p' heq
    have hc : upd p.2.1 id p.1 = upd p'.2.1 id p'.1 := congrArg Subtype.val heq
    have hd : p.1 = p'.1 := by
      have h := congrArg (fun c => rd c id) hc
      rwa [hrd_self, hrd_self] at h
    have hs1 : rd p.2.1 id = g z := by rw [← hg p.2.1, p.2.2.2]
    have hs2 : rd p'.2.1 id = g z := by rw [← hg p'.2.1, p'.2.2.2]
    have hc' : p.2.1 = p'.2.1 := by
      calc p.2.1 = upd p.2.1 id (rd p.2.1 id) := (hupd_self p.2.1 id).symm
        _ = upd (upd p.2.1 id p.1) id (g z) := by rw [hs1, hupd_idem]
        _ = upd (upd p'.2.1 id p'.1) id (g z) := by rw [hc]
        _ = upd p'.2.1 id (rd p'.2.1 id) := by rw [hupd_idem, hs2]
        _ = p'.2.1 := hupd_self p'.2.1 id
    exact Prod.ext hd (Subtype.ext hc')
  have hle := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, card_dig_eq, Fintype.card_subtype, Fintype.card_subtype] at hle
  simpa [Finset.filter_congr_decidable] using hle

end AbstractCoordBoundsU1

open Classical in
/-- **256-bit leaf freshness (`hfreshL`) for any leaf `id : ShdU1LeafId` across all 112 W16R2 trees**. -/
theorem freshU1LeafSalt_card {Q : Type} [DecidableEq Q] {k : ℕ}
    (P : ShdU1Coins × (Fin k → Dig) → Q) (id : ShdU1LeafId) (g : Q → Dig)
    (hg : ∀ s, g (P s) = shdU1LeafSalt s.1 id) (z : Q) :
    2 ^ 256 * (univ.filter (fun s : ShdU1Coins × (Fin k → Dig) => P s = z)).card
      ≤ Fintype.card (ShdU1Coins × (Fin k → Dig)) :=
  freshCoordU1_card shdU1LeafSalt shdU1CoinsSetLeaf shdU1LeafSalt_setLeaf_self shdU1CoinsSetLeaf_self
    shdU1CoinsSetLeaf_idem P id g hg z

open Classical in
/-- **256-bit leaf-leaf collision bound (`hpairs`) for any two distinct leaves `id₁ ≠ id₂` across all 112 W16R2 trees**. -/
theorem coll_pair_twoU1LeafSalts_card {Q : Type} [DecidableEq Q] {k : ℕ}
    (pts : ShdU1Coins × (Fin k → Dig) → Fin k → Q) {i j : Fin k} {id₁ id₂ : ShdU1LeafId} (hne : id₁ ≠ id₂)
    (g : Q → Dig) (hg₁ : ∀ s, g (pts s i) = shdU1LeafSalt s.1 id₁) (hg₂ : ∀ s, g (pts s j) = shdU1LeafSalt s.1 id₂) :
    2 ^ 256 * (univ.filter (fun s : ShdU1Coins × (Fin k → Dig) => pts s i = pts s j)).card
      ≤ Fintype.card (ShdU1Coins × (Fin k → Dig)) :=
  coll_pair_twoCoordsU1_card shdU1LeafSalt shdU1CoinsSetLeaf shdU1LeafSalt_setLeaf_self
    (fun c {_ _} h d => shdU1LeafSalt_setLeaf_ne c h d) shdU1CoinsSetLeaf_self shdU1CoinsSetLeaf_idem
    pts hne g hg₁ hg₂

open Classical in
/-- **Conditional 256-bit freshness (`hcond_hid`) for any unopened W16R2 leaf `id : ShdU1LeafId`**. -/
theorem cond_freshU1LeafSalt_card {Q Out : Type} [DecidableEq Q]
    (id : ShdU1LeafId) (out : ShdU1Coins → Out) (hout : ∀ c d, out (shdU1CoinsSetLeaf c id d) = out c)
    (pts : ShdU1Coins → Q) (g : Q → Dig) (hg : ∀ c, g (pts c) = shdU1LeafSalt c id) (o : Out) (z : Q) :
    2 ^ 256 * (univ.filter (fun c : ShdU1Coins => out c = o ∧ pts c = z)).card
      ≤ (univ.filter (fun c : ShdU1Coins => out c = o)).card :=
  cond_freshCoordU1_card shdU1LeafSalt shdU1CoinsSetLeaf shdU1LeafSalt_setLeaf_self shdU1CoinsSetLeaf_self
    shdU1CoinsSetLeaf_idem id out hout pts g hg o z

end ZK60.HonestShieldU1

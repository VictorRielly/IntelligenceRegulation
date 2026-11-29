/-
D63 Item (7), Wave 3A-part2 (`HonestShieldU1RunProg.lean`):
1. Whole-run deterministic W16R2 witness (`ShdU1RunWitness`) and 28-segment transcript program
   (`shdU1_incEndProg`, `shdU1_blkBodyProg`, `shdU1_runPreBlk`, `shdU1_runProg`) with `TProg.Sep`
   and exact `SqLE` bounds (`515`, `6451`, `515 + k * 6451`, `168890`), recursive in `k : ℕ`
   (never unrolled), at `w16r2Prm = ⟨14, 2, 280, 280⟩` (depth `15`, `Q = 280`, `sqLen = 70`).
2. Stage IN-C `OpenCollFamily` at depth `15` (`shdU1_incCollA`, `shdU1_incCollH`) and
   `shdU1_inc_audit_and_carry`, reusing the entire generic audit engine (`CollPlan`,
   `symCollFamily`, `openAuditOk_of_symSpec`, `BndCarryOk`, `buildClaim_bndCarryOk`) from
   `HonestShieldRunProg.lean`.

Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); never unfolds
`clog2 131072`, `embFoldL`, `tauTable`, `shdVi`, `shdU1Vo`, `shdU1_Pk0`, or `pubsU1`.
-/
import ZK60Formal.HonestShieldRunProg
import ZK60Formal.HonestShieldU1SegRefusal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open scoped ENNReal
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun
open ZK60.Exec.StageCheck (kI)
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Circuit (gP GF)
open ZK60.Exec.Block (BlockParams Cm Hist Acc SlotDef SlotProof SlotRec SlotS Tab TabS Priv PrivS
  Coord CoordS Sym Claims4 histOf slotShape maskCoef oneMinusProd buildClaim claimPoint rowLog fp2U
  labA labH labM absorbRoot)

/-! ## 1. Whole-Run Deterministic W16R2 Witness & 28-Segment Transcript Program (`shdU1_runPreBlk`, `shdU1_runProg`) -/

section RunProgramU1

/-- Oracle-independent honest witness tables & slot data for a full 28-segment W16R2 Shieldstral
T128 (`export_u1`, `w16r2Prm`, depth `15`, `A = 2504`, `H = 2606`) run at input `x` and verdict
`v := (classifySpecP Rp x).getD 0`. -/
structure ShdU1RunWitness {Hdr Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ) where
  TB : ℕ → Coins → Table
  hrB : ∀ k, k ≤ 26 → ∀ c, (TB k c).rows.length ≤ 38
  incTA : Coins → Table
  incM : Coins → MTable
  incTH : Coins → List Fp2 → Table
  incSlot : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
    (incCtx (shdVi tag Rp embDigest bInRow).pub ch))
  hrIncA : ∀ c, (incTA c).rows.length ≤ 41
  hrIncH : ∀ c ch, (incTH c ch).rows.length ≤ 76
  blkTA : ℕ → Coins → Table
  blkM : ℕ → Coins → MTable
  blkTH : ℕ → Coins → Fp2 → Fp2 → Fp2 → Table
  blkSlot : (k : ℕ) → Coins → SlotData (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
  hrBlkA : ∀ k, k < 26 → ∀ c, (blkTA k c).rows.length ≤ 2504
  hrBlkH : ∀ k, k < 26 → ∀ c b g a, (blkTH k c b g a).rows.length ≤ 2606
  outcTA : Coins → Table
  outcM : Coins → MTable
  outcTH : Coins → List Fp2 → Table
  outcSlot : Coins → SlotData (shdU1Vo tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0)).bp
  hrOutcA : ∀ c, (outcTA c).rows.length ≤ 76
  hrOutcH : ∀ c ch, (outcTH c ch).rows.length ≤ 38

/-- Stage IN-C `IncTables` projection from `ShdU1RunWitness` (`bRoot` at depth `15` for `w16r2Prm`). -/
noncomputable def ShdU1RunWitness.incTables {Hdr Coins : Type} {tag : MTag} {Rp : ClassifyRunPublicP shieldS0}
    {embDigest : Dig} {bInRow : ℕ} {wDigest : Dig} {bOutRow ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit}
    {epBase : Coins → EpxSalt 6} {x : shieldS0.Tok → ℕ}
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (H : HIn → Dig) (c : Coins) : IncTables (shdVi tag Rp embDigest bInRow) where
  bRoot := rootOf H tag 15 (W.TB 0 c)
  TA := W.incTA c
  M := W.incM c
  TH := W.incTH c
  TE := shdP_epTable (Hdr := Hdr) tag x (epBase c)
  slot := W.incSlot c

/-- W16R2 Block `k` `ShdBlkTables` projection from `ShdU1RunWitness`. -/
def ShdU1RunWitness.blkTables {Hdr Coins : Type} {tag : MTag} {Rp : ClassifyRunPublicP shieldS0}
    {embDigest : Dig} {bInRow : ℕ} {wDigest : Dig} {bOutRow ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit}
    {epBase : Coins → EpxSalt 6} {x : shieldS0.Tok → ℕ}
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (k : ℕ) (c : Coins) : ShdBlkTables (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) k where
  TB_prev := W.TB k c
  TB_next := W.TB (k + 1) c
  coreT := ⟨W.blkTA k c, W.blkM k c, W.blkTH k c, W.blkSlot k c⟩

/-- Stage OUT-C `OutcTables` projection from `ShdU1RunWitness`. -/
def ShdU1RunWitness.outcTables {Hdr Coins : Type} {tag : MTag} {Rp : ClassifyRunPublicP shieldS0}
    {embDigest : Dig} {bInRow : ℕ} {wDigest : Dig} {bOutRow ioIn ioOut : ℕ}
    {checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit}
    {epBase : Coins → EpxSalt 6} {x : shieldS0.Tok → ℕ}
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (c : Coins) : OutcTables (shdU1Vo tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0)) where
  TA := W.outcTA c
  M := W.outcM c
  TH := W.outcTH c
  TB := W.TB 26 c
  slot := W.outcSlot c

/-! ### Whole-run deterministic program chain (`0 → 515 → 515 + k * 6451 → 168890`) -/

private theorem sep_sqLE_bindP_u1 {α β : Type} (key : Option Dig) (m₁ m₂ mOut : ℕ)
    (p : TProg α) (f : α → TProg β)
    (hp : TProg.Sep key p ∧ SqLE m₁ p)
    (hf : ∀ a, TProg.Sep key (f a) ∧ SqLE m₂ (f a))
    (hle : m₁ + m₂ ≤ mOut) :
    TProg.Sep key (bindP p f) ∧ SqLE mOut (bindP p f) :=
  ⟨sep_bindP key p f hp.1 (fun a => (hf a).1),
   sqLE_mono (bindP p f) (m₁ + m₂) mOut (sqLE_bindP p f m₁ m₂ hp.2 (fun a => (hf a).2)) hle⟩

private theorem sep_sqLE_bOpen_done_u1 {α β : Type} (key : Option Dig) (prm : PcsPrm)
    (maxCl maxRows mP mOut : ℕ) (T : α → Table) (cl : α → List Exec.Block.ZClaim)
    (f : α × List (List Fp2) × List Dig → β) (p : TProg α)
    (hp : TProg.Sep key p ∧ SqLE mP p)
    (hrows : ∀ a, (T a).rows.length ≤ maxRows)
    (hle : mP + (maxCl + maxRows + (prm.nQ + 3) / 4) ≤ mOut) :
    TProg.Sep key (bindP (bOpenProg prm maxCl T cl p) (fun z => TProg.done (f z)))
      ∧ SqLE mOut (bindP (bOpenProg prm maxCl T cl p) (fun z => TProg.done (f z))) := by
  refine ⟨sep_bindP key _ _ (sep_bOpenProg key prm maxCl T cl p hp.1) (fun _ => trivial), ?_⟩
  have hB : SqLE mOut (bOpenProg prm maxCl T cl p) :=
    sqLE_mono _ _ mOut (sqLE_bOpenProg prm maxCl maxRows mP T cl p hp.2 hrows) hle
  exact sqLE_mono _ (mOut + 0) mOut (sqLE_bindP _ _ mOut 0 hB (fun _ => trivial)) (by omega)

/-- Stage IN-C end-of-segment deterministic transcript program (depth `15` for `TB_0`), returning
`acc.claims.out` (`SqLE 515`). -/
noncomputable def shdU1_incEndProg {Hdr Coins : Type} (tag : MTag) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (c : Coins) : TProg (List Exec.Block.ZClaim) :=
  let preHdr := fun c' => shdP_hdrProg tag hw hdr ((classifySpecP Rp x).getD 0) x (epBase c')
  let pH := incU1OpenHProg tag Rp embDigest bInRow preHdr (W.TB 0) W.incTA W.incM W.incTH W.incSlot c
  let pE := bOpenProg ⟨8, 8, 256, 256⟩ 1 (fun _ => shdP_epTable (Hdr := Hdr) tag x (epBase c))
    (fun y => y.1.1.1.2.2.claims.inp) pH
  bindP pE (fun z => TProg.done z.1.1.1.1.2.2.claims.out)

private theorem shdU1_incEndProg_sep_sq_aux {Hdr Coins : Type} (tag : MTag) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (preHdr : Coins → TProg Unit)
    (hsPre : ∀ c', TProg.Sep key (preHdr c')) (hsqPre : ∀ c', SqLE 0 (preHdr c')) (c : Coins) :
    let pH := incU1OpenHProg tag Rp embDigest bInRow preHdr (W.TB 0) W.incTA W.incM W.incTH W.incSlot c
    let pE := bOpenProg ⟨8, 8, 256, 256⟩ 1 (fun _ => shdP_epTable (Hdr := Hdr) tag x (epBase c))
      (fun y => y.1.1.1.2.2.claims.inp) pH
    TProg.Sep key (bindP pE (fun z => TProg.done z.1.1.1.1.2.2.claims.out))
      ∧ SqLE 515 (bindP pE (fun z => TProg.done z.1.1.1.1.2.2.claims.out)) := by
  intro pH pE
  have hH : TProg.Sep key pH ∧ SqLE (0 + 444) pH :=
    incU1OpenHProg_sep_sq tag Rp embDigest bInRow 0 key preHdr
      (W.TB 0) W.incTA W.incM W.incTH W.hrIncA W.hrIncH W.incSlot hsPre hsqPre c
  dsimp only [pE]
  exact sep_sqLE_bOpen_done_u1 key ⟨8, 8, 256, 256⟩ 1 6 (0 + 444) 515 _ _ _ pH hH
    (fun _ => (shdP_epTable_rows_length (Hdr := Hdr) tag x (epBase c)).le) (by decide)

theorem shdU1_incEndProg_sep_sq {Hdr Coins : Type} (tag : MTag) (key : Option Dig) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (c : Coins) :
    TProg.Sep key (shdU1_incEndProg tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W c)
      ∧ SqLE 515 (shdU1_incEndProg tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W c) := by
  unfold shdU1_incEndProg
  exact shdU1_incEndProg_sep_sq_aux tag key Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W
    (fun c' => shdP_hdrProg tag hw hdr ((classifySpecP Rp x).getD 0) x (epBase c'))
    (fun c' => @sep_shdP_hdrProg Hdr tag hw hdr ((classifySpecP Rp x).getD 0) x (epBase c') key)
    (fun c' => @sqLE_shdP_hdrProg Hdr tag hw hdr ((classifySpecP Rp x).getD 0) x (epBase c')) c

/-- W16R2 Block `k` deterministic body program (`w16r2Prm`, depth `15` for `TB`, `TA`, `TH`,
`Q = 280`), returning `acc.claims.out` (`SqLE 6451`). -/
noncomputable def shdU1_blkBodyProg {Hdr Coins : Type} (tag : MTag) (Rp : ClassifyRunPublicP shieldS0)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (k : ℕ) (c : Coins) (pend : List Exec.Block.ZClaim) : TProg (List Exec.Block.ZClaim) :=
  let P := shdU1_Pk0 tag ioIn ioOut checkOpening Rp k
  let pH := blkU1OpenHProg tag P k (blkDig k) (fun _ : Coins => TProg.done ())
    (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k) (W.blkSlot k) c
  let pB := bOpenProg w16r2Prm 2 (fun _ => W.TB k c) (fun y => pend ++ y.1.1.1.2.2.claims.inp) pH
  bindP pB (fun z => TProg.done z.1.1.1.1.2.2.claims.out)

theorem shdU1_blkBodyProg_sep_sq {Hdr Coins : Type} (tag : MTag) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (k : ℕ) (hk : k < 26) (c : Coins) (pend : List Exec.Block.ZClaim) :
    TProg.Sep key (shdU1_blkBodyProg tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c pend)
      ∧ SqLE 6451 (shdU1_blkBodyProg tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c pend) := by
  unfold shdU1_blkBodyProg; dsimp only
  have hH := blkU1OpenHProg_sep_sq tag ioIn ioOut checkOpening Rp hR k hk (blkDig k) 0 key
    (fun _ : Coins => TProg.done ()) (W.TB (k + 1)) (W.blkTA k) (W.blkM k) (W.blkTH k)
    (W.hrBlkA k hk) (W.hrBlkH k hk) (W.blkSlot k) (fun _ => trivial) (fun _ => trivial) c
  exact sep_sqLE_bOpen_done_u1 key w16r2Prm 2 38 (0 + 6341) 6451 _ _ _ _ hH
    (fun _ => W.hrB k (by omega) c) (by decide)

/-- **Pre-Block `k` deterministic W16R2 transcript program** (`k = 0` = after IN-C; `k = 26` = before OUT-C),
returning the carried pending boundary claims `cr.pending`. Defined by recursion on `k : ℕ` (never unrolled). -/
noncomputable def shdU1_runPreBlk {Hdr Coins : Type} (tag : MTag) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x) :
    ℕ → Coins → TProg (List Exec.Block.ZClaim)
  | 0, c => shdU1_incEndProg tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W c
  | k + 1, c =>
    if k < 26 then
      bindP (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c)
        (fun pend => shdU1_blkBodyProg tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c pend)
    else shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c

theorem shdU1_runPreBlk_sep_sq {Hdr Coins : Type} (tag : MTag) (key : Option Dig) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x) :
    ∀ k c,
      TProg.Sep key (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c)
      ∧ SqLE (515 + min k 26 * 6451)
          (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c) := by
  intro k
  induction k with
  | zero =>
    intro c
    rw [show shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W 0 c
          = shdU1_incEndProg tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W c from rfl,
        show 515 + min 0 26 * 6451 = 515 from rfl]
    exact shdU1_incEndProg_sep_sq tag key hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x W c
  | succ k ih =>
    intro c
    by_cases hk : k < 26
    · have heq : shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W (k + 1) c
          = bindP (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c)
              (fun pend => shdU1_blkBodyProg tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c pend) := by
        change (if k < 26 then
            bindP (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c)
              (fun pend => shdU1_blkBodyProg tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c pend)
          else shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c) = _
        rw [ite_eq_left hk]
      rw [heq]
      exact sep_sqLE_bindP_u1 key (515 + min k 26 * 6451) 6451 (515 + min (k + 1) 26 * 6451) _ _
        (ih c)
        (fun pend => shdU1_blkBodyProg_sep_sq tag key Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k hk c pend)
        (by omega)
    · have heq : shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W (k + 1) c
          = shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c := by
        change (if k < 26 then
            bindP (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c)
              (fun pend => shdU1_blkBodyProg tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c pend)
          else shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c) = _
        rw [ite_eq_right hk]
      rw [heq, show min (k + 1) 26 = min k 26 by omega]
      exact ih c

theorem shdU1_runPreBlk_sep {Hdr Coins : Type} (tag : MTag) (key : Option Dig) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x) :
    ∀ k c, TProg.Sep key
      (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c) :=
  fun k c => (shdU1_runPreBlk_sep_sq tag key hw hdr Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c).1

theorem shdU1_runPreBlk_sqLE {Hdr Coins : Type} (tag : MTag) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x) :
    ∀ k, k ≤ 26 → ∀ c, SqLE (515 + k * 6451)
      (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c) := by
  intro k hk c
  have h := shdU1_runPreBlk_sep_sq tag none hw hdr Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W k c
  rw [Nat.min_eq_left hk] at h
  exact h.2

/-- Full 28-segment W16R2 Shieldstral T128 (`export_u1`) deterministic transcript program (`SqLE 168890`). -/
noncomputable def shdU1_runProg {Hdr Coins : Type} (tag : MTag) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (c : Coins) : TProg Unit :=
  let v := (classifySpecP Rp x).getD 0
  bindP (shdU1_runPreBlk tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W 26 c)
    (fun pend =>
      let pH := outcOpenHProg tag Rp wDigest bOutRow v (fun _ : Coins => TProg.done ()) W.outcTA W.outcM W.outcTH W.outcSlot c
      let pB := bOpenProg w16r2Prm 2 (fun _ => W.TB 26 c) (fun y => pend ++ y.1.1.1.2.2.claims.inp) pH
      bindP pB (fun _ => TProg.done ()))

theorem shdU1_runProg_sep_sq {Hdr Coins : Type} (tag : MTag) (key : Option Dig) (hw : Hdr → ClsHdrW) (hdr : Hdr)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (blkDig : ℕ → Dig) (epBase : Coins → EpxSalt 6) (x : shieldS0.Tok → ℕ)
    (W : ShdU1RunWitness (Hdr := Hdr) tag Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening epBase x)
    (c : Coins) :
    TProg.Sep key (shdU1_runProg tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W c)
      ∧ SqLE 168890 (shdU1_runProg tag hw hdr Rp embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W c) := by
  unfold shdU1_runProg; dsimp only
  have h26 := shdU1_runPreBlk_sep_sq tag key hw hdr Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening blkDig epBase x W 26 c
  have hH := shdP_outcOpenHProg_sep_sq tag Rp wDigest bOutRow ((classifySpecP Rp x).getD 0) 0 key
    (fun _ : Coins => TProg.done ()) W.outcTA W.outcM W.outcTH W.hrOutcA W.hrOutcH W.outcSlot
    (fun _ => trivial) (fun _ => trivial) c
  exact sep_sqLE_bindP_u1 key (515 + min 26 26 * 6451) (539 + 110) 168890 _ _ h26
    (fun _ => sep_sqLE_bOpen_done_u1 key w16r2Prm 2 38 (0 + 539) (539 + 110) _ _ _ _ hH
      (fun _ => W.hrB 26 le_rfl c) (by decide))
    (by decide)

end RunProgramU1

/-! ## 2. Stage IN-C `OpenCollFamily` & `OpenAuditOk` + Output Carry (`B_0`, Depth `15`) -/

section StageInU1Audit

private def incU1PrivsA : List (ℕ × PrivS) :=
  [(0, ⟨.a, [(0, false)], 12, (List.replicate 4 (CoordS.fixed .zero)) ++ Exec.Block.DefW16.rhoC 0 8, 33, 0⟩),
   (1, ⟨.a, [(0, false)], 12, Exec.Block.DefW16.rhoC 0 12, 35, 0⟩),
   (2, ⟨.a, [(4096, false)], 17, Exec.Block.DefW16.rhoC 0 17, 37, 0⟩)]

private def incU1PrivsH : List (ℕ × PrivS) :=
  [(1, ⟨.h, [(0, false), (4096, true)], 12, Exec.Block.DefW16.rhoC 0 12, 68, 0⟩),
   (2, ⟨.h, [(8192, false), (139264, true)], 17, Exec.Block.DefW16.rhoC 0 17, 70, 0⟩),
   (3, ⟨.h, [(270336, false), (274432, true)], 12, Exec.Block.DefW16.rhoC 0 12, 72, 0⟩)]

private def incU1GroupsA : List SymGroup :=
  dedupSymGroupsOrder (incU1PrivsA.filterMap (fun sp => (privSymKey 12 sp.2).map (fun k => (sp.1, k))))

private def incU1GroupsH : List SymGroup :=
  dedupSymGroupsOrder (incU1PrivsH.filterMap (fun sp => (privSymKey 12 sp.2).map (fun k => (sp.1, k))))

private def incU1Mains : ℕ → ℕ | 0 => 8 | 1 => 12 | 2 => 17 | 3 => 12 | _ => 0
private def incU1Exts : ℕ → ℕ | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 1 | _ => 0
private def incU1DrawsF : ℕ → ℕ | 0 => 8 | 1 => 17 | 2 => 20 | _ => 0

private theorem incU1SpecA_ok :
    incU1GroupsA.length = 3
      ∧ checkSymSpec 4 12 33 39 3 false incU1Mains incU1Exts incU1DrawsF incU1PrivsA incU1GroupsA = true := by
  decide +kernel

private theorem incU1SpecH_ok :
    incU1GroupsH.length = 3
      ∧ checkSymSpec 4 12 68 74 3 true incU1Mains incU1Exts incU1DrawsF incU1PrivsH incU1GroupsH = true := by
  decide +kernel

private theorem shdU1_incLay_audit_nums (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (embFold : List Fp2 → List Fp2) :
    let L := incLay (shdP_incPub Rp embDigest embFold) 14
    L.aRows = 41 ∧ L.aProx = 39 ∧ L.aSiteRows = List.range' 33 6
      ∧ L.hRows = 76 ∧ L.hProx = 74 ∧ L.hSiteRows = List.range' 68 6 ∧ L.hURows = (66, 67)
      ∧ L.aOff incA_TOK = 0 ∧ L.aOff incA_MULT = 4096
      ∧ L.hOff incH_Q = (0, 4096) ∧ L.hOff incH_TAB = (8192, 139264) ∧ L.hOff incH_U = (270336, 274432)
      ∧ L.aMaskBase = 33 ∧ L.hMaskBase = 68
      ∧ L.logupSumClaim.parts =
          [⟨0, 12, kI 1, []⟩, ⟨4096, 12, (kI 1).mul fp2U, []⟩,
           ⟨8192, 17, kI (-1), []⟩, ⟨139264, 17, (kI (-1)).mul fp2U, []⟩,
           ⟨66 * 2 ^ 12, 12, Fp2.one, []⟩, ⟨67 * 2 ^ 12, 12, Fp2.one.mul fp2U, []⟩] := by
  intro L
  obtain ⟨hti, hvoc, -, -, -⟩ := shdP_incPub_logs Rp embDigest embFold
  have hlt : (shdP_incPub Rp embDigest embFold).lt = 12 := rfl
  have hlogN : L.logN = 12 := rfl
  have hk1 : kI 1 = Fp2.one := by decide
  have haL : L.aLog = [12, 17] := by change [(shdP_incPub Rp embDigest embFold).tiLog, (shdP_incPub Rp embDigest embFold).vocLog] = _; rw [hti, hvoc]
  have hhL : L.hLog = [12, 17, 12] := by change [(shdP_incPub Rp embDigest embFold).tiLog, (shdP_incPub Rp embDigest embFold).vocLog, (shdP_incPub Rp embDigest embFold).lt] = _; rw [hti, hvoc, hlt]
  have haRL : L.aRowsL = [1, 32] := by unfold Lay.aRowsL; rw [haL, hlogN]; decide
  have hhRL : L.hRowsL = [1, 32, 1] := by unfold Lay.hRowsL; rw [hhL, hlogN]; decide
  have haMb : L.aMaskBase = 33 := by unfold Lay.aMaskBase Lay.aDataRows; rw [haRL]; rfl
  have hhMb : L.hMaskBase = 68 := by unfold Lay.hMaskBase Lay.hDataRows; rw [hhRL]; rfl
  have haPr : L.aProx = 39 := by unfold Lay.aProx; rw [haMb]; rfl
  have hhPr : L.hProx = 74 := by unfold Lay.hProx; rw [hhMb]; rfl
  have haO0 : L.aOff incA_TOK = 0 := by unfold Lay.aOff Lay.n; rw [haRL]; rfl
  have haO1 : L.aOff incA_MULT = 4096 := by unfold Lay.aOff Lay.n; rw [haRL]; rfl
  have hhO0 : L.hOff incH_Q = (0, 4096) := by unfold Lay.hOff Lay.n; rw [hhRL]; rfl
  have hhO1 : L.hOff incH_TAB = (8192, 139264) := by unfold Lay.hOff Lay.n; rw [hhRL]; rfl
  have hhO2 : L.hOff incH_U = (270336, 274432) := by unfold Lay.hOff Lay.n; rw [hhRL]; rfl
  refine ⟨by unfold Lay.aRows; rw [haPr], haPr, by unfold Lay.aSiteRows; rw [haMb, haPr],
    by unfold Lay.hRows; rw [hhPr], hhPr, by unfold Lay.hSiteRows; rw [hhMb, hhPr],
    by unfold Lay.hURows Lay.n; rw [show L.hU = incH_U from rfl, hhO2, hlogN]; decide,
    haO0, haO1, hhO0, hhO1, hhO2, haMb, hhMb, ?_⟩
  unfold Lay.logupSumClaim
  have hlen3 : L.hLog.length = 3 := by rw [hhL]; rfl
  rw [hlen3, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.cons_append, List.cons_append, List.nil_append]
  rw [show L.hOff 0 = (0, 4096) from hhO0, show L.hOff 1 = (8192, 139264) from hhO1,
    show L.hOff 2 = (270336, 274432) from hhO2, hhL]
  have hs0 : L.hSign.getD 0 0 = 1 := rfl
  have hs1 : L.hSign.getD 1 0 = -1 := rfl
  have hs2 : L.hSign.getD 2 0 = 1 := rfl
  rw [hs0, hs1, hs2, hk1]; rfl

private theorem shdU1_incDefine_privs (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
    (cx : IncCtx) (s : ℕ) (hs : s < 4) (hist : Hist) (dr : List Fp2) (df : SlotDef)
    (hlen : dr.length = incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s)
    (hcan : ∀ a ∈ dr, a.Canon)
    (hdef : incDefine (shdP_incPub Rp embDigest (embFoldL Rp.inp)) (shdP_incGeo bInRow) cx s hist dr = .ok df)
    (ev : Sym → Fp2) (hev0 : ev .zero = Fp2.zero) :
    privsCm .a df.tabs = (incU1PrivsA.filter (fun q => decide (q.1 = s))).map (fun q => q.2.eval ev)
      ∧ privsCm .h df.tabs = (incU1PrivsH.filter (fun q => decide (q.1 = s))).map (fun q => q.2.eval ev)
      ∧ privsCm .inp df.tabs = (if s = 0 then [⟨.inp, [(0, Fp2.one)], 8, StageV.rhoC 0 8, 1, 0⟩] else [])
      ∧ privsCm .out df.tabs = (if s = 1 then [⟨.out, [(0, Fp2.one)], 19, StageV.rhoC 5 12 ++ fixedC cx.rEmb, bInRow, 0⟩] else []) := by
  let I := shdP_incPub Rp embDigest (embFoldL Rp.inp); let G := shdP_incGeo bInRow; let L := incLay I 14
  obtain ⟨hti, hvoc, hep, -, -⟩ := shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)
  have hti' : I.tiLog = 12 := hti
  have hvoc' : I.vocLog = 17 := hvoc
  have hep' : I.inEpWords = 256 := hep
  have hepc : clog2 I.inEpWords = 8 := by rw [hep', shdP_clog2_256]
  have htbits : I.tBits = 7 := shdP_clog2_128
  have hbin : I.bInLog = 19 := by show Nat.log2 (128 * 4096) = 19; exact (Nat.log2_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, -, -, -, -, -, haO0, haO1, hhO0, hhO1, hhO2, haMb, hhMb, -⟩ :=
    shdU1_incLay_audit_nums Rp embDigest (embFoldL Rp.inp)
  have haO0' : L.aOff incA_TOK = 0 := haO0
  have haO1' : L.aOff incA_MULT = 4096 := haO1
  have hhO0' : L.hOff incH_Q = (0, 4096) := hhO0
  have hhO1' : L.hOff incH_TAB = (8192, 139264) := hhO1
  have hhO2' : L.hOff incH_U = (270336, 274432) := hhO2
  have haMb' : L.aMaskBase = 33 := haMb
  have hhMb' : L.hMaskBase = 68 := hhMb
  have h123 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases h123 with rfl | rfl | rfl | rfl
  · change incDefIO I G dr = .ok df at hdef; rw [incDefIO_ok I G dr] at hdef; cases hdef
    have hlog0 : L.aLog.getD incA_TOK 0 = 12 := hti
    have hpa0 : L.prefixA 0 = 0 := rfl
    refine ⟨?_, rfl, ?_, rfl⟩
    · change ([⟨.a, [(L.aOff incA_TOK, Fp2.one)], L.aLog.getD incA_TOK 0,
          fixedC (List.replicate (I.tiLog - clog2 I.inEpWords) Fp2.zero) ++ StageV.rhoC 0 (clog2 I.inEpWords),
          L.aMaskBase + 2 * (L.prefixA 0 + 0), 0⟩] : List Priv) =
        ([⟨.a, [(0, Fp2.one)], 12,
          ((List.replicate 4 (CoordS.fixed .zero)) ++ Exec.Block.DefW16.rhoC 0 8).map (CoordS.eval ev), 33, 0⟩] : List Priv)
      rw [haO0', haMb', hlog0, hpa0, hti', hepc]
      change ([⟨.a, [(0, Fp2.one)], 12,
          [Exec.Block.Coord.fixed Fp2.zero, Exec.Block.Coord.fixed Fp2.zero,
           Exec.Block.Coord.fixed Fp2.zero, Exec.Block.Coord.fixed Fp2.zero] ++ StageV.rhoC 0 8, 33, 0⟩] : List Priv) =
        ([⟨.a, [(0, Fp2.one)], 12,
          [Exec.Block.Coord.fixed (ev .zero), Exec.Block.Coord.fixed (ev .zero),
           Exec.Block.Coord.fixed (ev .zero), Exec.Block.Coord.fixed (ev .zero)] ++ StageV.rhoC 0 8, 33, 0⟩] : List Priv)
      rw [hev0]
    · change ([⟨.inp, [(0, Fp2.one)], clog2 I.inEpWords, StageV.rhoC 0 (clog2 I.inEpWords), 1, 0⟩] : List Priv) = _
      rw [hepc]; rfl
  · change incDefQZC I G cx dr = .ok df at hdef; rw [shdP_incDraws_eq_run] at hlen
    let y : Fin 17 → shdP_K := fun j => (dr.getD j.val Fp2.zero).toK shdP_U
    have hw : stgWords shdP_U shdP_hbij y = dr := stgWords_toK shdP_U shdP_hbij shdP_hU dr hcan 17 hlen
    have hne : ∀ j ∈ Z_range 17 I.tiLog 5, y j ≠ 0 := fun j hj hy0 => by
      obtain ⟨_, hm⟩ := incDefQZC_err shdP_U shdP_hbij shdP_hU I G cx y ⟨j, hj, hy0⟩; rw [hw] at hm; rw [hm] at hdef; cases hdef
    have hok := incDefQZC_ok shdP_U shdP_hbij shdP_hU I G cx (by omega) y hne
    rw [hw] at hok; rw [hok] at hdef; cases hdef
    have hlogA : L.aLog.getD incA_TOK 0 = 12 := hti
    have hlogH : L.hLog.getD incH_Q 0 = 12 := hti
    have hpa1 : L.prefixA 1 = 1 := rfl
    have hph1 : L.prefixH 1 = 0 := rfl
    refine ⟨?_, ?_, rfl, ?_⟩
    · change ([⟨.a, [(L.aOff incA_TOK, Fp2.one)], L.aLog.getD incA_TOK 0,
          StageV.rhoC 0 (L.aLog.getD incA_TOK 0), L.aMaskBase + 2 * (L.prefixA 1 + 0), 0⟩] : List Priv) = _
      rw [haO0', haMb', hlogA, hpa1]; rfl
    · change ([⟨.h, [((L.hOff incH_Q).1, Fp2.one), ((L.hOff incH_Q).2, fp2U)],
          L.hLog.getD incH_Q 0, StageV.rhoC 0 (L.hLog.getD incH_Q 0), L.hMaskBase + 2 * (L.prefixH 1 + 0), 0⟩] : List Priv) = _
      rw [hhO0', hhMb', hlogH, hph1]; rfl
    · change ([⟨.out, [(0, Fp2.one)], I.bInLog, StageV.rhoC (I.tiLog - I.tBits) I.tiLog ++ fixedC cx.rEmb, bInRow, 0⟩] : List Priv) = _
      rw [hbin, hti', htbits]; rfl
  · change incDefTZC I G cx dr = .ok df at hdef; rw [shdP_incDraws_eq_run] at hlen
    let y : Fin 20 → shdP_K := fun j => (dr.getD j.val Fp2.zero).toK shdP_U
    have hw : stgWords shdP_U shdP_hbij y = dr := stgWords_toK shdP_U shdP_hbij shdP_hU dr hcan 20 hlen
    have hne : ∀ j ∈ Z_range 20 I.vocLog 3, y j ≠ 0 := fun j hj hy0 => by
      obtain ⟨_, hm⟩ := incDefTZC_err shdP_U shdP_hbij shdP_hU I G cx y ⟨j, hj, hy0⟩; rw [hw] at hm; rw [hm] at hdef; cases hdef
    have hok := incDefTZC_ok shdP_U shdP_hbij shdP_hU I G cx (by omega) y hne
    rw [hw] at hok; rw [hok] at hdef; cases hdef
    have hlogA : L.aLog.getD incA_MULT 0 = 17 := hvoc
    have hlogH : L.hLog.getD incH_TAB 0 = 17 := hvoc
    have hpa2 : L.prefixA 2 = 2 := rfl
    have hph2 : L.prefixH 2 = 1 := rfl
    refine ⟨?_, ?_, rfl, rfl⟩
    · change ([⟨.a, [(L.aOff incA_MULT, Fp2.one)], L.aLog.getD incA_MULT 0,
          StageV.rhoC 0 (L.aLog.getD incA_MULT 0), L.aMaskBase + 2 * (L.prefixA 2 + 0), 0⟩] : List Priv) = _
      rw [haO1', haMb', hlogA, hpa2]; rfl
    · change ([⟨.h, [((L.hOff incH_TAB).1, Fp2.one), ((L.hOff incH_TAB).2, fp2U)],
          L.hLog.getD incH_TAB 0, StageV.rhoC 0 (L.hLog.getD incH_TAB 0), L.hMaskBase + 2 * (L.prefixH 2 + 0), 0⟩] : List Priv) = _
      rw [hhO1', hhMb', hlogH, hph2]; rfl
  · change incDefZS I G = .ok df at hdef; rw [incDefZS_ok I G] at hdef; cases hdef
    have hlogH : L.hLog.getD incH_U 0 = 12 := rfl
    have hph3 : L.prefixH 3 = 2 := rfl
    refine ⟨rfl, ?_, rfl, rfl⟩
    change ([⟨.h, [((L.hOff incH_U).1, Fp2.one), ((L.hOff incH_U).2, fp2U)],
        L.hLog.getD incH_U 0, StageV.rhoC 0 (L.hLog.getD incH_U 0), L.hMaskBase + 2 * (L.prefixH 3 + 0), 0⟩] : List Priv) = _
    rw [hhO2', hhMb', hlogH, hph3]; rfl

private theorem slotProve_congr_idx_u1 {H : HIn → Dig} {Pf : ℕ → BlockParams} {Df : (s : ℕ) → SlotData (Pf s)}
    {a b : ℕ} (hab : a = b) {hist : Hist} {acc : Acc} {t : Tr}
    {res : Except Unit (SlotProof × SlotRec × Acc × Tr)}
    (h : slotProve H (Pf a) (Df a) a hist acc t = res) :
    slotProve H (Pf b) (Df b) b hist acc t = res := by
  subst hab; exact h

/-- W16R2 Stage IN-C `A` opening collision family (depth `15` for `TB`, `3` collision sites). -/
noncomputable def shdU1_incCollA {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch))) : OpenCollFamily Lq Coins 3 :=
  let V := shdVi tag Rp embDigest bInRow
  symCollFamily Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga
    (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc) 4 (mPre + 117) 20 20
    incU1Mains incU1DrawsF incU1GroupsA 3 3 rfl
    (fun s hsLt c => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c).1)
    (fun s hsLt c => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c).2)
    (fun s hsLt _ => by change incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s ≤ 20; rw [shdP_incDraws_eq_run]; interval_cases s <;> norm_num) (by omega)

/-- W16R2 Stage IN-C `H` opening collision family (depth `15` for `TB`, `6` collision sites). -/
noncomputable def shdU1_incCollH {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch))) : OpenCollFamily Lq Coins 6 :=
  let V := shdVi tag Rp embDigest bInRow
  symCollFamily Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga
    (incU1SlotEndProg tag Rp embDigest bInRow pre TB TA M TH Dc) 4 (mPre + 117) 20 20
    incU1Mains incU1DrawsF incU1GroupsH 4 6 rfl
    (fun s hsLt c => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c).1)
    (fun s hsLt c => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c).2)
    (fun s hsLt _ => by change incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s ≤ 20; rw [shdP_incDraws_eq_run]; interval_cases s <;> norm_num) (by omega)

/-- **W16R2 Stage IN-C `A`, `H` `OpenAuditOk` + `B_0` carry & `inp` length discharge** (depth `15`
for `TB`, matching `incU1Seg_refuse_cover` verbatim). -/
theorem shdU1_inc_audit_and_carry {α Coins : Type} [Fintype Coins] [Nonempty Coins]
    (Lq : ℕ) (hLq : 47 ≤ Lq) (key : Option Dig) (domain : List UInt8) (hdom : domain.length ≠ 35)
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (embDigest : Dig) (bInRow : ℕ)
    (hbIn : bInRow = 32 ∨ bInRow = 34)
    (pre : Coins → TProg α) (mPre : ℕ) (hs : ∀ c, TProg.Sep key (pre c)) (hsq : ∀ c, SqLE mPre (pre c))
    (hmPre : mPre + 1000 < 2 ^ 64)
    (TB TA : Coins → Table) (M : Coins → MTable) (TH : Coins → List Fp2 → Table)
    (Dc : Coins → (ch : List Fp2) → SlotData ((shdVi tag Rp embDigest bInRow).bp
      (incCtx (shdVi tag Rp embDigest bInRow).pub ch)))
    (G : QB Lq → Dig) (c : Coins) (D : IncData (shdVi tag Rp embDigest bInRow))
    (hB : D.bRoot = rootOf (liftH G) tag 15 (TB c))
    (hA : D.aRoot = rootOf (liftH G) tag 14 (TA c))
    (hM : D.maskRoot = rootOf (liftH G) tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c)))
    (hH : ∀ ch, D.hRoot ch = rootOf (liftH G) tag 14 (TH c ch))
    (hD : D.slot = Dc c)
    (sps : List SlotProof) (recs : List SlotRec) (acc : Acc) (t4 : Tr)
    (hsl :
      let V := shdVi tag Rp embDigest bInRow
      let ch := (incCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).1
      stSlotsProve (liftH G) (V.bp (incCtx V.pub ch)) (incElog V.pub V.geo.bLogN) (D.slot ch) Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {}
        (absorbRoot (liftH G) (incCh (liftH G) V D ((pre c).final (liftH G) (Tr.newKeyed (liftH G) domain key)).1).2 labH (D.hRoot ch) V.lay.hRows V.lay.logN)
        = .ok (sps, recs, acc, t4)) :
    let V := shdVi tag Rp embDigest bInRow
    OpenAuditOk ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, incAGroups⟩ 12 3 3
        (shdU1_incCollA Lq hLq key domain hdom tag Rp embDigest bInRow pre mPre hs hsq hmPre TB TA M TH Dc) G c acc.claims.a
      ∧ OpenAuditOk ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, incHGroups⟩ 12 4 6
          (shdU1_incCollH Lq hLq key domain hdom tag Rp embDigest bInRow pre mPre hs hsq hmPre TB TA M TH Dc) G c
          (acc.claims.h ++ [V.lay.logupSumClaim])
      ∧ acc.claims.inp.length = 1
      ∧ BndCarryOk bInRow acc.claims.out := by
  let V := shdVi tag Rp embDigest bInRow
  let t0 := Tr.newKeyed (liftH G) domain key
  let tStart := ((pre c).final (liftH G) t0).1
  let ch := (incCh (liftH G) V D tStart).1
  let hd := fun c' => incHeadProg V c' (pre c') (rootOfP tag 15 (TB c')) (rootOfP tag 14 (TA c'))
    (rootOfP tag 12 (mTab 4 (cosetPt (rootFp 12)) (M c'))) (fun ch' => rootOfP tag 14 (TH c' ch'))
  have hF : (hd c).final (liftH G) t0
      = (absorbRoot (liftH G) (incCh (liftH G) V D tStart).2 labH (D.hRoot ch) V.lay.hRows V.lay.logN, (c, ch)) := by
    rw [final_incHeadProg, hH]; unfold ch incCh; rw [hB, hA, hM]
  have hfam : famProve (liftH G) (incPf V (c, ch)) (incDf V Dc (c, ch)) Fp2.zero Fp2.zero Fp2.zero 4 [] 0 {}
      (absorbRoot (liftH G) (incCh (liftH G) V D tStart).2 labH (D.hRoot ch) V.lay.hRows V.lay.logN)
      = .ok (sps, recs, acc, t4) := by
    rw [← stSlotsProve_eq_fam, ← hD]; exact hsl
  obtain ⟨haR, haP, haS, hhR, hhP, hhS, hhU, -, -, -, -, -, -, -, hsumParts⟩ :=
    shdU1_incLay_audit_nums Rp embDigest (embFoldL Rp.inp)
  have hVlay : V.lay = incLay (shdP_incPub Rp embDigest (embFoldL Rp.inp)) 14 := rfl
  have hShape : ∀ s, s < 4 → (slotShape (incPf V (c, ch) s) s).1 = incU1Mains s ∧ incU1Mains s ≤ 20
      ∧ (slotShape (incPf V (c, ch) s) s).2.1 = incU1Exts s := fun s hsLt => by
    change (slotShape (V.bp (incCtx V.pub ch)) s).1 = _ ∧ _ ∧ (slotShape (V.bp (incCtx V.pub ch)) s).2.1 = _
    rw [shdP_incSlotShape_eq_run]; interval_cases s <;> decide
  have hdEq : ∀ s, s < 4 → (incPf V (c, ch) s).draws s = incU1DrawsF s := fun s hsLt => by
    change incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s = _
    rw [shdP_incDraws_eq_run]; interval_cases s <;> rfl
  have hPartsA : acc.claims.a.map Exec.Block.ZClaim.parts = incU1PrivsA.map (fun sp =>
      let r := recs.getD sp.1 rec0
      let ev := Sym.eval (histOf Fp2.zero Fp2.zero Fp2.zero (recs.take sp.1)) sp.1 r.draws
      let p := sp.2.eval ev
      (buildClaim (incPf V (c, ch) sp.1) p (claimPoint p r.rho) (oneMinusProd r.es) (maskCoef r.es p.extRound) Fp2.zero).parts) ++ [] := by
    have hfp := famProve_claims_parts (liftH G) (incPf V (c, ch)) (incDf V Dc (c, ch)) Fp2.zero Fp2.zero Fp2.zero .a
      (fun s recs1 dr => (incU1PrivsA.filter (fun q => decide (q.1 = s))).map
        (fun q => q.2.eval (Sym.eval (histOf Fp2.zero Fp2.zero Fp2.zero recs1) s dr)))
      4 [] 0 {} _ sps recs acc t4 hfam (fun i hi recs1 dr df _ hdf hdrLen hcan => by
        rw [Nat.zero_add] at hdf hdrLen ⊢
        exact (shdU1_incDefine_privs Rp embDigest bInRow (incCtx V.pub ch) i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero recs1) dr df hdrLen hcan hdf
          (Sym.eval (histOf Fp2.zero Fp2.zero Fp2.zero recs1) i dr) rfl).1)
    exact hfp
  have hPartsH : (acc.claims.h ++ [V.lay.logupSumClaim]).map Exec.Block.ZClaim.parts = incU1PrivsH.map (fun sp =>
      let r := recs.getD sp.1 rec0
      let ev := Sym.eval (histOf Fp2.zero Fp2.zero Fp2.zero (recs.take sp.1)) sp.1 r.draws
      let p := sp.2.eval ev
      (buildClaim (incPf V (c, ch) sp.1) p (claimPoint p r.rho) (oneMinusProd r.es) (maskCoef r.es p.extRound) Fp2.zero).parts)
      ++ [V.lay.logupSumClaim.parts] := by
    have hfp := famProve_claims_parts (liftH G) (incPf V (c, ch)) (incDf V Dc (c, ch)) Fp2.zero Fp2.zero Fp2.zero .h
      (fun s recs1 dr => (incU1PrivsH.filter (fun q => decide (q.1 = s))).map
        (fun q => q.2.eval (Sym.eval (histOf Fp2.zero Fp2.zero Fp2.zero recs1) s dr)))
      4 [] 0 {} _ sps recs acc t4 hfam (fun i hi recs1 dr df _ hdf hdrLen hcan => by
        rw [Nat.zero_add] at hdf hdrLen ⊢
        exact (shdU1_incDefine_privs Rp embDigest bInRow (incCtx V.pub ch) i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero recs1) dr df hdrLen hcan hdf
          (Sym.eval (histOf Fp2.zero Fp2.zero Fp2.zero recs1) i dr) rfl).2.1)
    rw [List.map_append, List.map_singleton]
    exact congrArg (· ++ [V.lay.logupSumClaim.parts]) hfp
  have hAudA : OpenAuditOk ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, incAGroups⟩ 12 3 3
      (shdU1_incCollA Lq hLq key domain hdom tag Rp embDigest bInRow pre mPre hs hsq hmPre TB TA M TH Dc) G c acc.claims.a := by
    have h := openAuditOk_of_symSpec Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga hd
      4 12 41 33 39 3 3 3 (mPre + 117) 20 20 incU1Mains incU1Exts incU1DrawsF incU1PrivsA incU1GroupsA none rfl
      (fun s hsLt c' => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c').1)
      (fun s hsLt c' => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c').2)
      (fun s hsLt _ => by change incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s ≤ 20; rw [shdP_incDraws_eq_run]; interval_cases s <;> norm_num)
      (by omega) (by norm_num) rfl rfl (by rw [incU1SpecA_ok.1]; rfl) incU1SpecA_ok.2 G c (c, ch) _ hF
      hShape hdEq (fun sp hsp => by
        simp only [incU1PrivsA, List.mem_cons, List.not_mem_nil, or_false] at hsp; rcases hsp with rfl | rfl | rfl <;> rfl)
      sps recs acc t4 hfam (fun _ _ _ _ h => by cases h) acc.claims.a hPartsA
    change OpenAuditOk ⟨V.lay.aRows, V.lay.aSiteRows, none, V.lay.aProx, incAGroups⟩ 12 3 3 _ G c acc.claims.a
    rw [hVlay, haR, haP, haS]; exact h
  have hAudH : OpenAuditOk ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, incHGroups⟩ 12 4 6
      (shdU1_incCollH Lq hLq key domain hdom tag Rp embDigest bInRow pre mPre hs hsq hmPre TB TA M TH Dc) G c
      (acc.claims.h ++ [V.lay.logupSumClaim]) := by
    let sumPre : List Exec.Block.ZPart :=
      [⟨0, 12, kI 1, []⟩, ⟨4096, 12, (kI 1).mul fp2U, []⟩, ⟨8192, 17, kI (-1), []⟩, ⟨139264, 17, (kI (-1)).mul fp2U, []⟩]
    have h := openAuditOk_of_symSpec Lq hLq key domain hdom (incPf V) (incDf V Dc) incBga hd
      4 12 76 68 74 3 4 6 (mPre + 117) 20 20 incU1Mains incU1Exts incU1DrawsF incU1PrivsH incU1GroupsH
      (some (66, 67, V.lay.logupSumClaim, sumPre)) rfl
      (fun s hsLt c' => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c').1)
      (fun s hsLt c' => (incU1SlotEndProg_sep_sq tag Rp embDigest bInRow mPre key pre TB TA M TH Dc hs hsq s (Nat.le_of_lt hsLt) c').2)
      (fun s hsLt _ => by change incDraws (shdP_incPub Rp embDigest (embFoldL Rp.inp)) s ≤ 20; rw [shdP_incDraws_eq_run]; interval_cases s <;> norm_num)
      (by omega) (by norm_num) rfl rfl (by rw [incU1SpecH_ok.1]; rfl) incU1SpecH_ok.2 G c (c, ch) _ hF
      hShape hdEq (fun sp hsp => by
        simp only [incU1PrivsH, List.mem_cons, List.not_mem_nil, or_false] at hsp; rcases hsp with rfl | rfl | rfl <;> rfl)
      sps recs acc t4 hfam (fun u0 u1 sc pre' hso => by
        have he := Option.some.inj hso; simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine ⟨rfl, rfl, hsumParts, fun q hq => ?_⟩
        simp only [sumPre, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by norm_num, by unfold partHi; norm_num⟩)
      (acc.claims.h ++ [V.lay.logupSumClaim]) hPartsH
    change OpenAuditOk ⟨V.lay.hRows, V.lay.hSiteRows, some V.lay.hURows, V.lay.hProx, incHGroups⟩ 12 4 6 _ G c _
    rw [hVlay, hhR, hhP, hhS, hhU]; exact h
  have hInpLen : acc.claims.inp.length = 1 := by
    have hfp := famProve_claims_parts (liftH G) (incPf V (c, ch)) (incDf V Dc (c, ch)) Fp2.zero Fp2.zero Fp2.zero .inp
      (fun s _ _ => if s = 0 then [⟨.inp, [(0, Fp2.one)], 8, StageV.rhoC 0 8, 1, 0⟩] else [])
      4 [] 0 {} _ sps recs acc t4 hfam (fun i hi recs1 dr df _ hdf hdrLen hcan => by
        rw [Nat.zero_add] at hdf hdrLen ⊢
        exact (shdU1_incDefine_privs Rp embDigest bInRow (incCtx V.pub ch) i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero recs1) dr df hdrLen hcan hdf (fun _ => Fp2.zero) rfl).2.2.1)
    have hfp' : acc.claims.inp.map Exec.Block.ZClaim.parts =
        [(buildClaim (incPf V (c, ch) 0) ⟨.inp, [(0, Fp2.one)], 8, StageV.rhoC 0 8, 1, 0⟩
            (claimPoint ⟨.inp, [(0, Fp2.one)], 8, StageV.rhoC 0 8, 1, 0⟩ (recs.getD 0 rec0).rho)
            (oneMinusProd (recs.getD 0 rec0).es) (maskCoef (recs.getD 0 rec0).es 0) Fp2.zero).parts] := hfp
    have hl := congrArg List.length hfp'
    simpa only [List.length_map, List.length_singleton] using hl
  have hOutCarry : BndCarryOk bInRow acc.claims.out := by
    have hfp := famProve_claims_parts (liftH G) (incPf V (c, ch)) (incDf V Dc (c, ch)) Fp2.zero Fp2.zero Fp2.zero .out
      (fun s _ _ => if s = 1 then [⟨.out, [(0, Fp2.one)], 19, StageV.rhoC 5 12 ++ fixedC (incCtx V.pub ch).rEmb, bInRow, 0⟩] else [])
      4 [] 0 {} _ sps recs acc t4 hfam (fun i hi recs1 dr df _ hdf hdrLen hcan => by
        rw [Nat.zero_add] at hdf hdrLen ⊢
        exact (shdU1_incDefine_privs Rp embDigest bInRow (incCtx V.pub ch) i hi
          (histOf Fp2.zero Fp2.zero Fp2.zero recs1) dr df hdrLen hcan hdf (fun _ => Fp2.zero) rfl).2.2.2)
    have hpartsOut : acc.claims.out.map Exec.Block.ZClaim.parts =
        [(buildClaim (incPf V (c, ch) 1)
            ⟨.out, [(0, Fp2.one)], 19, StageV.rhoC 5 12 ++ fixedC (incCtx V.pub ch).rEmb, bInRow, 0⟩
            (claimPoint ⟨.out, [(0, Fp2.one)], 19, StageV.rhoC 5 12 ++ fixedC (incCtx V.pub ch).rEmb, bInRow, 0⟩
              (recs.getD 1 rec0).rho)
            (oneMinusProd (recs.getD 1 rec0).es) (maskCoef (recs.getD 1 rec0).es 0) Fp2.zero).parts] := hfp
    cases hout : acc.claims.out with
    | nil => have hl := congrArg List.length hpartsOut; rw [hout] at hl; simp at hl
    | cons cl rest =>
      cases rest with
      | cons _ _ => have hl := congrArg List.length hpartsOut; rw [hout] at hl; simp at hl
      | nil =>
        rw [hout, List.map_singleton, List.singleton_inj] at hpartsOut
        obtain ⟨_, _, hslot⟩ := famProve_split (liftH G) (incPf V (c, ch)) (incDf V Dc (c, ch)) _ _ _ 4 [] 0 {} _ sps recs acc t4 hfam
        obtain ⟨_, _, _, _, sp1, r1, _, _, _, _, hget1, hsp1⟩ := hslot 1 (by omega)
        simp only [Nat.zero_add, List.length_nil] at hget1
        have hsp1' := slotProve_congr_idx_u1 (Nat.zero_add 1) hsp1
        obtain ⟨_, _, _, _, _, he1, he1L, _, _, _, _⟩ := slotProve_ok_struct (liftH G) (incPf V (c, ch) 1) _ 1 _ _ _ sp1 r1 _ _ hsp1'
        have hchLen : ch.length = 15 := by
          unfold ch incCh; rw [chalVec_length]; exact (shdP_incPub_logs Rp embDigest (embFoldL Rp.inp)).2.2.2.2
        have hptLen : (claimPoint ⟨.out, [(0, Fp2.one)], 19, StageV.rhoC 5 12 ++ fixedC (incCtx V.pub ch).rEmb, bInRow, 0⟩
            (recs.getD 1 rec0).rho).length = 19 := by
          unfold claimPoint incCtx fixedC StageV.rhoC
          simp only [List.length_map, List.length_append, List.length_range', List.length_drop, hchLen]
        have he1L' : (recs.getD 1 rec0).es.length = 1 := by rw [hget1]; exact he1L.trans (hShape 1 (by omega)).2.2
        have hbc := buildClaim_bndCarryOk (incPf V (c, ch) 1)
          ⟨.out, [(0, Fp2.one)], 19, StageV.rhoC 5 12 ++ fixedC (incCtx V.pub ch).rEmb, bInRow, 0⟩
          _ (recs.getD 1 rec0).es cl.value bInRow rfl rfl rfl hptLen rfl hbIn
          (fun e he => by rw [hget1] at he; exact (he1 e he).1)
          (fun e he => by rw [hget1] at he; exact (he1 e he).2) (by change 0 < (recs.getD 1 rec0).es.length; omega)
        obtain ⟨cl2, hcl2Eq, hfl2, hsu2, hun2⟩ := hbc
        have hpeq : cl.parts = cl2.parts := by rw [hpartsOut, List.singleton_inj.mp hcl2Eq.symm]; rfl
        refine ⟨cl, rfl, by rw [hpeq]; exact hfl2, ?_, fun q hq => by
          have h := hun2 q (by rw [← hpeq]; exact hq); unfold claimKey at h ⊢; rw [hpeq]; exact h⟩
        unfold SurvivingAuditClaim at hsu2 ⊢; unfold claimWeight at hsu2 ⊢; rw [hpeq]; exact hsu2
  exact ⟨hAudA, hAudH, hInpLen, hOutCarry⟩

end StageInU1Audit

end ZK60.HonestShieldU1

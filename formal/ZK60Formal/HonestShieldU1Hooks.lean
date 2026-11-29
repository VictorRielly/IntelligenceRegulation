/-
D63 Item (7), Wave 3B-part2 (`HonestShieldU1Hooks.lean`):
concrete verifier hooks (`ShieldU1RunReg` + verbatim reuse of `ShdPolicy`, `ShdRegTables`, `ShdHdr`,
`shdPreA`, `shdPreB`, `shdCheck0`, `shdDigest`, and their non-trivial refusal controls from
`HonestShieldHooks.lean`), concrete-hook `ProductionReadyL` on `shdU1_honestRunP`
(`shdU1_honest_productionReadyL_hooks`), AND Finding `L69-1` ZK-guarded W16R2 prover & hooks closure
(`shdU1_blkSegP_zkGuarded`, `shdU1_blkSegP_run_zk`, `shdU1_honestRunP_zk`, and
`shdU1_honest_productionReadyL_hooks_zk`), ready for Wave 4's `HonestShieldU1ZKProgInst.lean` to
discharge the single remaining premise `W_zk : ShdU1ZKProgWitness`.

### Scope & Honesty Notes
1. Verifier policy/header/table/block-digest hooks (`ShdPolicy`, `ShdRegTables`, `ShdHdr`, `shdPreA`,
   `shdPreB`, `shdCheck0`, `shdDigest`) and pure boundary-check bridges (`shdP_bndCheckPure`,
   `shdP_bndCheckPure_err_implies_checkOpeningExec`, `shdP_checkOpeningExec_implies_bndCheckPure`)
   are reused verbatim from `HonestShieldTop.lean`, `HonestShieldHooks.lean`, and
   `HonestShieldZKFixedOps.lean`.
2. `shdU1_blkSegP_zkGuarded` enforces `checkOpeningExec H shdP_bndOpenGeom 14` on incoming internal
   boundary claims `B_0..25` (matching the Rust prover, `TE`, `B_26`, and all `A`/`H` openings so
   `openingAuditOk = true` holds on every non-refused boundary opening), while preserving `hsegIn`,
   `hsegBlk`, `hsegOut`, and whole-run `hcover` against the verifier's `shdP_bndCheckPure` hook.
3. Only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`); all proofs complete.
-/
import ZK60Formal.HonestShieldHooks
import ZK60Formal.HonestShieldZKFixedOps
import ZK60Formal.HonestShieldU1Top

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace ZK60.HonestShieldU1

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Exec.StageCheck ZK60.Sound
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestRun
open ZK60.HonestShield
open ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP RunBlock classifyModelP classifySpecP classifyArithP)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1 ShieldU1Run)
open ZK60.Block (BlockPublic)
open ZK60.Exec.Block (BlockParams Cm Segment SegGeom)

/-! ## 1. Tightened Registered W16R2 Profile Predicate (`ShieldU1RunReg`) -/

section RegisteredProfileU1

/-- Tightened registered W16R2 Shieldstral (`export_u1`) run predicate: combines `ShieldU1Run Rp`
(all 26 layer calibrations match `shieldExportU1`) with the registered vocabulary size
`Rp.inp.V = 131072` (as constructed by `StageX.Valid.shieldIn`), eliminating standalone `hV131072`. -/
def ShieldU1RunReg (Rp : ClassifyRunPublicP shieldS0) : Prop :=
  ShieldU1Run Rp ∧ Rp.inp.V = 131072

theorem shieldU1RunReg_of_shieldIn (q : List ℕ) (n : ℕ) (emb : ℕ → Fin 3072 → ℤ)
    (bs : List (RunBlock shieldS0)) (hbs : bs.map RunBlock.cal = shieldExportU1.map shieldCal)
    (out : Out.OutCPublic shieldS0.d) (row : Fin 128) :
    ShieldU1RunReg (⟨StageX.Valid.shieldIn shieldS0 q n emb, bs, out, row⟩ : ClassifyRunPublicP shieldS0) :=
  ⟨hbs, rfl⟩

end RegisteredProfileU1

/-! ## 2. Concrete-Hook `ProductionReadyL` on `shdU1_honestRunP` -/

section ConcreteHooksU1

/-- **Concrete-verifier-hooks W16R2 `ProductionReadyL` corollary (pure ROM)**:
instantiates `HonestShieldU1Top.shdU1_honest_productionReadyL` with the concrete non-trivial
header-policy checks `shdPreA policy reg`, `shdPreB regBlkDig`, per-block statement check
`shdCheck0 regBlkDig`, block-digest projection `shdDigest`, W16R2 opening check
`checkField shdU1_blkOpenGeom`, and pure boundary check `shdP_bndCheckPure`, discharging `hhdrFit`,
`hpol`, `hdig`, `hCheck0`, `hV131072` (from `ShieldU1RunReg`), and all block/opening-check hypotheses.
The single remaining structured premise is `W_zk : ShdU1ZKProgWitness`. -/
theorem shdU1_honest_productionReadyL_hooks {Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ) (hfloor : policy.minWholeRunBits ≤ wholeRunBits)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (W_zk : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain w.shape
      (shdU1_runV tag key shdU1_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) Rp
        reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
        (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
        (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
      (shdU1_honestRunP tag Rp hReg.1 hweights hinPub houtPub
        (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
        (shdCheck0 regBlkDig) shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
        epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := ShdHdr Lq) tag epBase).base) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
        (clsStart shdU1_runDomain key shdHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP tag Rp hReg.1 hweights hinPub houtPub
          (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0 regBlkDig) shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl)
          epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdHdr Lq) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  shdU1_honest_productionReadyL tag Lq hL20 hL64 key w.shape Rp hReg.1 shdHdrW (fun hd => hd.wFit)
    (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdDigest
    (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
    reg.embDigest 32 reg.wDigest 34
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused (shdBlkDigFn regBlkDig)
    (shdDigest_honest reg regBlkDig w hwFit wholeRunBits)
    hReg.2 hweights hinPub houtPub
    ⟨shdPreA_honest policy reg regBlkDig w hwFit wholeRunBits hfloor,
     shdPreB_honest reg regBlkDig w hwFit wholeRunBits⟩
    epBase incRndOf blkRndOf outcRndOf
    (fun k hk _ _ _ _ => shdCheck0_honest reg regBlkDig w hwFit wholeRunBits _ _ k hk)
    shdU1_blk_hgrpA_of_checkOpeningExec
    shdU1_blk_hgrpH_of_checkOpeningExec
    (fun _ _ _ cl _ h => shdP_blk_hgrpB_of_pure cl h)
    (fun _ _ _ e h => ⟨e, h⟩)
    (fun _ _ _ e h => ⟨e, h⟩)
    (fun G _ _ cl t e _ herr => shdP_bndCheckPure_err_implies_checkOpeningExec (liftH G) cl t e herr)
    W_zk

end ConcreteHooksU1

/-! ## 3. Finding `L69-1` ZK-Guarded W16R2 Prover & Hooks Closure (`shdU1_honestRunP_zk`) -/

section L69_1ClosureU1

/-- **ZK-guarded W16R2 block segment prover (`L69-1` fix)**: identical to `shdU1_blkSegP_guarded`
except that the prover additionally enforces `checkOpeningExec H shdP_bndOpenGeom 14` on incoming
boundary claims `B_k` (`k < 26`), matching the Rust prover, `TE`, `B_26`, and all `A`/`H` openings
so `openingAuditOk = true` holds on every non-refused boundary opening. -/
noncomputable def shdU1_blkSegP_zkGuarded {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) : SegP St X Coins where
  run H s x c bnd start cr t :=
    (shdU1_blkSegP_guarded tag Pk sgeom check paths digest bRows bLogN
      (fun _ _ cl t0 => checkOpeningExec H shdP_bndOpenGeom 14 cl t0) bndOpen Ly Pb W k).run
      H s x c bnd start cr t

private theorem shdU1_blkSegP_zkGuarded_run_eq {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd start : Dig) (cr : Carry) (t : Tr) :
    (shdU1_blkSegP_zkGuarded tag Pk sgeom check paths digest bRows bLogN bndOpen Ly Pb W k).run
      H s x c bnd start cr t
      = (shdU1_blkSegP_guarded tag Pk sgeom check paths digest bRows bLogN
          (fun _ _ cl t0 => checkOpeningExec H shdP_bndOpenGeom 14 cl t0) bndOpen Ly Pb W k).run
          H s x c bnd start cr t := by
  dsimp only [shdU1_blkSegP_zkGuarded]

/-- Whenever `shdU1_blkSegP_zkGuarded` succeeds, `shdU1_blkSegP_guarded` with pure `shdP_bndCheckPure`
returns the exact same result (reusing `shdP_checkOpeningExec_implies_bndCheckPure`). -/
theorem shdU1_blkSegP_zkGuarded_implies_pure {St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ) (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd start : Dig) (cr : Carry) (t : Tr)
    (res : (Dig → List UInt8) × Carry × Tr)
    (hrun : (shdU1_blkSegP_zkGuarded tag Pk sgeom check paths digest bRows bLogN bndOpen Ly Pb W k).run
      H s x c bnd start cr t = .ok res) :
    (shdU1_blkSegP_guarded tag Pk sgeom check paths digest bRows bLogN
      (fun _ _ cl _ => shdP_bndCheckPure cl) bndOpen Ly Pb W k).run
      H s x c bnd start cr t = .ok res := by
  dsimp only [shdU1_blkSegP_zkGuarded] at hrun
  unfold shdU1_blkSegP_guarded at hrun ⊢
  dsimp only at hrun ⊢
  unfold blockFrame d12aBlockProf at hrun ⊢
  dsimp only at hrun ⊢
  by_cases hbad : blkU1AlphaBad Ly Pb
      (bgaOf H (Pk k) (rootOf H tag 15 (W H s x c k).coreT.TA)
        (rootOf H tag 12 (mTab 23 (cosetPt (rootFp 12)) (W H s x c k).coreT.M))
        (Exec.Block.absorbRoot H
          ((t.absorbU64 H labRunStage (UInt64.ofNat (k + 1))).absorb H labRunBlock (digest s k).toList)
          labB (rootOf H tag 15 (W H s x c k).TB_next) (bRows (k + 1)) (bLogN (k + 1)))) = true
  · rw [ite_eq_left hbad] at hrun; cases hrun
  · rw [ite_eq_right hbad] at hrun ⊢
    unfold shdU1_blkSegP at hrun ⊢
    dsimp only [blockFrame, d12aBlockProf] at hrun ⊢
    by_cases hown : decide (cr.root = rootOf H tag 15 (W H s x c k).TB_prev
        ∧ ∀ cl ∈ cr.pending, ClaimTrue shdP_U (2 ^ 14) 14 (W H s x c k).TB_prev.rows (toZClaim cl)) = true
    · rw [ite_eq_left hown] at hrun ⊢
      cases hcp : coreProve H (Pk k) _ _ with
      | error e => rw [hcp] at hrun; cases hrun
      | ok R =>
        rw [hcp] at hrun; dsimp only at hrun ⊢
        cases hbc : checkOpeningExec H shdP_bndOpenGeom 14 (cr.pending ++ R.acc.claims.inp) R.t7 with
        | error e => rw [hbc] at hrun; cases hrun
        | ok u =>
          cases u
          rw [hbc] at hrun; dsimp only at hrun ⊢
          rw [shdP_checkOpeningExec_implies_bndCheckPure H _ _ hbc]
          dsimp only
          exact hrun
    · rw [ite_eq_right hown] at hrun; cases hrun

/-- Generic `SegComplete` transfer from `shdU1_blkSegP_guarded` (pure `shdP_bndCheckPure`) to
`shdU1_blkSegP_zkGuarded` via `shdU1_blkSegP_zkGuarded_implies_pure`. -/
theorem shdU1_blkSegP_zkGuarded_segComplete {Γ St X Coins : Type} (tag : MTag) (Pk : ℕ → BlockParams)
    (sgeom : St → ℕ → SegGeom) (check : St → ℕ → Except String Unit)
    (paths : St → Segment → Except String Unit) (digest : St → ℕ → Dig)
    (bRows bLogN : ℕ → ℕ)
    (bndOpen : (HIn → Dig) → St → ℕ → Dig → List Exec.Block.ZClaim → Exec.Block.OpeningZk → Tr → Except String Tr)
    (Ly : ShieldLayer) (Pb : BlockPublic (shieldShape Ly))
    (W : (HIn → Dig) → St → X → Coins → (k : ℕ) → ShdBlkTables Pk k)
    (k : ℕ)
    (adm : X → Prop) (hOf : Γ → HIn → Dig) (stOf : Γ → X → Coins → St)
    (V : SegV St)
    (hPure : SegComplete adm hOf stOf
      (shdU1_blkSegP_guarded tag Pk sgeom check paths digest bRows bLogN
        (fun _ _ cl _ => shdP_bndCheckPure cl) bndOpen Ly Pb W k) V) :
    SegComplete adm hOf stOf
      (shdU1_blkSegP_zkGuarded tag Pk sgeom check paths digest bRows bLogN bndOpen Ly Pb W k) V :=
  fun g x c bnd cr t enc cr' t' hx hrun =>
    hPure g x c bnd cr t enc cr' t' hx
      (shdU1_blkSegP_zkGuarded_implies_pure tag Pk sgeom check paths digest bRows bLogN bndOpen Ly Pb W k
        (hOf g) (stOf g x c) x c bnd (Exec.Block.posTag (hOf g) t) cr t (enc, cr', t') hrun)

/-- Total ZK-guarded W16R2 block segment prover family (`ℕ → SegP`), matching `shdU1_blkSegP_run`. -/
noncomputable def shdU1_blkSegP_run_zk {Hdr Coins : Type} (tag : MTag) (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid)
    (hAct0 : ∀ b ∈ Rp.blks, b.pub.act 0 2048 = 0)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand)
    (k : ℕ) : SegP (ClsStmt Hdr) (shieldS0.Tok → ℕ) Coins :=
  if hk : k < 26 then
    shdU1_blkSegP_zkGuarded tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
      (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
      (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14) (shdU1_bndOpen tag 38)
      (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
      (shdU1_blkTables_total tag ioIn ioOut checkOpening Rp hR hweights hinPub hAct0 incRndOf blkRndOf) k
  else
    ⟨fun _ _ _ _ _ _ _ _ => .error ()⟩

/-- **Unified concrete ZK-guarded honest W16R2 Shieldstral `export_u1` prover (`RunP`)**:
exact W16R2 twin of `shdP_honestRunP_zk` — identical to `shdU1_honestRunP` on `hdr`, `inC`, `outC`,
and `refused`, with `blk` upgraded to `shdU1_blkSegP_run_zk` so internal boundaries `B_0..25` check
`openingChallenges` on the prover side (`L69-1`). -/
noncomputable def shdU1_honestRunP_zk {Hdr Coins : Type}
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand) :
    RunP Hdr (shieldS0.Tok → ℕ) Coins where
  hdr := hdr
  inC := inSegP _ (shdP_incP tag Rp embDigest bInRow
    (fun H _ x c => shdU1_incTables (Hdr := Hdr) tag Rp embDigest bInRow H x (epBase c) (incRndOf c)))
  blk := shdU1_blkSegP_run_zk tag ioIn ioOut checkOpening Rp hR hweights hinPub
    (fun b hb => (hweights b hb).act0) check0 digest incRndOf blkRndOf
  outC := outSegP _ (shdU1_outcP tag Rp wDigest bOutRow
    (shdU1_outcTables_total tag Rp wDigest bOutRow houtPub
      (shdU1_bndTableLast_total Rp hR hweights hinPub incRndOf blkRndOf) outcRndOf))
  refused := refused

private theorem proveSegs_congr_u1 {St X Coins : Type} (H : HIn → Dig) (s : St) (x : X) (c : Coins) (bnd : Dig) :
    ∀ (ps₁ ps₂ : List (SegP St X Coins)) (cr : Carry) (t : Tr),
      List.Forall₂ (fun p₁ p₂ => ∀ bnd' st' cr' t', p₁.run H s x c bnd' st' cr' t' = p₂.run H s x c bnd' st' cr' t') ps₁ ps₂ →
      proveSegs H s x c bnd ps₁ cr t = proveSegs H s x c bnd ps₂ cr t
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => absurd h (by simp)
  | _ :: _, [], _, _, h => absurd h (by simp)
  | p₁ :: ps₁, p₂ :: ps₂, cr, t, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    unfold proveSegs
    rw [h1 bnd (Exec.Block.posTag H t) cr t]
    cases p₂.run H s x c bnd (Exec.Block.posTag H t) cr t with
    | error e => rfl
    | ok r =>
      dsimp only [Bind.bind, Except.bind]
      rw [proveSegs_congr_u1 H s x c bnd ps₁ ps₂ r.2.1 r.2.2 h2]

private theorem forall₂_append_u1 {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 ht1, h2 => .cons h1 (forall₂_append_u1 ht1 h2)

private theorem forall₂_map_range_u1 {α β : Type} {R : α → β → Prop} (f : ℕ → α) (g : ℕ → β) :
    ∀ (n : ℕ), (∀ k, k < n → R (f k) (g k)) →
      List.Forall₂ R ((List.range n).map f) ((List.range n).map g)
  | 0, _ => List.Forall₂.nil
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.map_append, List.map_singleton, List.map_singleton]
    exact forall₂_append_u1 (forall₂_map_range_u1 f g n (fun k hk => h k (Nat.lt_succ_of_lt hk)))
      (List.Forall₂.cons (h n (Nat.lt_succ_self n)) List.Forall₂.nil)

private theorem clsStmtOfP_eq_of_hdr_u1 {S : Block.BlockShape} {Hdr Salt Coins : Type}
    (R : ClassifyRunPublicP S) (Lq : ℕ) (P₁ P₂ : RunP Hdr (S.Tok → ℕ) Coins)
    (hhdr : P₁.hdr = P₂.hdr) (Cin : PlaneCommit (S.Tok → ℕ) (ClsStmt Hdr) Salt)
    (h64 : 64 ≤ Lq) (hr : 8 * Cin.R ≤ Lq) (base : Coins → Salt) :
    clsStmtOfP R Lq P₁ Cin h64 hr base = clsStmtOfP R Lq P₂ Cin h64 hr base := by
  funext G x c; unfold clsStmtOfP; rw [hhdr]

/-- **`hsegIn` for `shdU1_honestRunP_zk`**. -/
theorem shdU1_honestRunP_zk_hsegIn {Hdr Coins : Type}
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand) :
    let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.inC
      (inSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheckV).inC) :=
  shdU1_inc_segComplete_of_adm tag Lq hL20 Rp hinPub hV131072 embDigest bInRow epBase incRndOf
    (clsStmtOfP Rp Lq
      (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (fun _ _ _ _ => rfl)

/-- **`hsegBlk` for `shdU1_honestRunP_zk`** against the W16R2 verifier with pure `shdP_bndCheckPure`. -/
theorem shdU1_honestRunP_zk_hsegBlk {Hdr Coins : Type}
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 2504 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 2606 14).length = 9) :
    let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    ∀ k, k < 26 →
      SegComplete (classifyModelP Rp).admissible liftH
        (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
          (shdP_honestIn (Hdr := Hdr) tag epBase).base)
        (P.blk k)
        (blockSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdU1_segPaths digest
          (fun _ _ cl _ => shdP_bndCheckPure cl)).blk k) := by
  intro P k hk
  let P_pure : RunP Hdr (shieldS0.Tok → ℕ) Coins :=
    { hdr := hdr
      inC := P.inC
      blk := shdU1_blkSegP_run tag ioIn ioOut checkOpening Rp hR hweights hinPub
        (fun b hb => (hweights b hb).act0) check0 digest (fun _ _ cl _ => shdP_bndCheckPure cl)
        incRndOf blkRndOf
      outC := P.outC
      refused := refused }
  have hst : clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base
    = clsStmtOfP Rp Lq P_pure (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base :=
    clsStmtOfP_eq_of_hdr_u1 Rp Lq P P_pure rfl (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base
  have hCheck0' : ∀ k', k' < 26 → ∀ G x' c', (classifyModelP Rp).admissible x' →
      check0 (clsStmtOfP Rp Lq P_pure (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x' c') k' = .ok () := by
    intro k' hk' G' x' c' hx'
    rw [← hst]
    exact hCheck0 k' hk' G' x' c' hx'
  have hc0 := shdU1_blk_segComplete_runV_valid tag Lq hL20 key Rp hR hw preA preB check0 digest
    (fun _ _ cl _ => shdP_bndCheckPure cl) ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
    hweights hinPub houtPub incRndOf blkRndOf P_pure epBase (fun _ _ => rfl) hCheck0' hgrpA hgrpH
    (fun _ _ _ cl _ h => shdP_blk_hgrpB_of_pure cl h) k hk
  have hPureEq : P_pure.blk k =
      shdU1_blkSegP_guarded tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
        (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
        (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14)
        (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38)
        (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
        (shdU1_blkTables_total tag ioIn ioOut checkOpening Rp hR hweights hinPub
          (fun b hb => (hweights b hb).act0) incRndOf blkRndOf) k := by
    change shdU1_blkSegP_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ k = _
    unfold shdU1_blkSegP_run
    exact dite_eq_left hk
  have hZkEq : P.blk k =
      shdU1_blkSegP_zkGuarded tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
        (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
        (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14)
        (shdU1_bndOpen tag 38) (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
        (shdU1_blkTables_total tag ioIn ioOut checkOpening Rp hR hweights hinPub
          (fun b hb => (hweights b hb).act0) incRndOf blkRndOf) k := by
    change shdU1_blkSegP_run_zk _ _ _ _ _ _ _ _ _ _ _ _ _ k = _
    unfold shdU1_blkSegP_run_zk
    exact dite_eq_left hk
  rw [hst, hZkEq]
  rw [hPureEq] at hc0
  exact shdU1_blkSegP_zkGuarded_segComplete tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
    (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
    (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14)
    (shdU1_bndOpen tag 38) (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
    (shdU1_blkTables_total tag ioIn ioOut checkOpening Rp hR hweights hinPub
      (fun b hb => (hweights b hb).act0) incRndOf blkRndOf) k
    (classifyModelP Rp).admissible liftH _ _ hc0

/-- **`hsegOut` for `shdU1_honestRunP_zk`**. -/
theorem shdU1_honestRunP_zk_hsegOut {Hdr Coins : Type}
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand) :
    let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    SegComplete (classifyModelP Rp).admissible liftH
      (clsStmtOfP Rp Lq P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base)
      P.outC
      (outSeg (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheckV).outC) :=
  shdU1_outc_segComplete_of_adm tag Rp wDigest bOutRow Lq houtPub
    (shdU1_bndTableLast_total Rp hR hweights hinPub incRndOf blkRndOf)
    outcRndOf
    (clsStmtOfP Rp Lq
      (shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base)
    (fun _ _ _ _ => rfl)
    (fun _ x c hx => by
      unfold shdU1_bndTableLast_total
      rw [dite_eq_left hx]
      exact shdU1_bndTableAt_last_outcSpec Rp hR hweights hinPub houtPub (incRndOf c) (blkRndOf c) x hx)

open Classical in
/-- **Per-oracle `ShdU1RunProverMatch` and segment-run agreement for `shdU1_honestRunP_zk`**:
at any fixed oracle `H0 : HIn → Dig`, `shdU1_honestRunP_zk` executes identically to `shdU1_honestRunP`
with boundary check `bcH0 := fun _ _ cl t => checkOpeningExec H0 shdP_bndOpenGeom 14 cl t`, which
satisfies `ShdU1RunProverMatch` against `shdU1_honestRunWitness` on every admissible input `x`. -/
theorem shdU1_honestRunP_zk_proverMatch {Hdr Coins : Type}
    (tag : MTag) (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hdr : Hdr) (refused : ClsStmt Hdr)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (H0 : HIn → Dig) (x : shieldS0.Tok → ℕ) (hx : (classifyModelP Rp).admissible x) :
    let bcH0 : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit :=
      fun _ _ cl t => checkOpeningExec H0 shdP_bndOpenGeom 14 cl t
    let P_zk := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    let P_eq := shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bcH0 epBase incRndOf blkRndOf outcRndOf
    ShdU1RunProverMatch tag Rp hR embDigest bInRow wDigest bOutRow ioIn ioOut checkOpening bcH0 blkDig epBase
      P_eq x
      (shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x)
    ∧ (∀ k, k < 26 → ∀ s x' c bnd st cr t,
        (P_zk.blk k).run H0 s x' c bnd st cr t = (P_eq.blk k).run H0 s x' c bnd st cr t) := by
  intro bcH0 P_zk P_eq
  refine ⟨shdU1_honestRun_proverMatch tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
    checkOpening embDigest bInRow wDigest bOutRow check0 digest bcH0 blkDig hdig
    epBase incRndOf blkRndOf outcRndOf x hx, ?_⟩
  intro k hk s x' c bnd st cr t
  dsimp only [P_zk, P_eq, shdU1_honestRunP_zk, shdU1_honestRunP]
  unfold shdU1_blkSegP_run_zk shdU1_blkSegP_run
  rw [dite_eq_left hk, dite_eq_left hk]
  exact shdU1_blkSegP_zkGuarded_run_eq tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
    (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
    (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14) (shdU1_bndOpen tag 38)
    (shdU1_layer k hk) (shdU1_blkPub Rp hR k hk)
    (shdU1_blkTables_total tag ioIn ioOut checkOpening Rp hR hweights hinPub
      (fun b hb => (hweights b hb).act0) incRndOf blkRndOf)
    k H0 s x' c bnd st cr t

/-- **`O.refuse` (`hcover`) for `shdU1_honestRunP_zk`**: at any fixed oracle `G`, `shdU1_honestRunP_zk`
runs identically to `shdU1_honestRunP` with `bndCheck := fun _ _ cl t => checkOpeningExec (liftH G)
shdP_bndOpenGeom 14 cl t`, discharged directly by `shdU1_refuse_hcover_at`. -/
theorem shdU1_honestRunP_zk_hcover {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (paths : ClsStmt Hdr → Segment → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheckV : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (hdr : Hdr) (refused : ClsStmt Hdr) (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e') :
    let P := shdU1_honestRunP_zk tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest epBase incRndOf blkRndOf outcRndOf
    let W := shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf
    ∀ x, (classifyModelP Rp).admissible x → ∀ G c,
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheckV)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c = .error () →
      ∃ i, (shdU1_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow blkDig epBase W x i).fires shdP_U G c := by
  intro P W x hx G c herr
  let bcG : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit :=
    fun _ _ cl t => checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t
  let P_eq := shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
    embDigest bInRow wDigest bOutRow check0 digest bcG epBase incRndOf blkRndOf outcRndOf
  have hpm := shdU1_honestRunP_zk_proverMatch tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut
    checkOpening embDigest bInRow wDigest bOutRow check0 digest blkDig hdig
    epBase incRndOf blkRndOf outcRndOf (liftH G)
  have hsegEq :
      honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheckV)
        P (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c
      = honestSegs
        (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
          (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bcG)
        P_eq (liftH G)
        (honestRoot (shdP_cin Hdr tag) Lq (le64_of_le20 hL20) (shdP_hr tag hL20) G x
          ((shdP_honestIn (Hdr := Hdr) tag epBase).base c))
        ((classifySpecP Rp x).getD 0) x c := by
    unfold honestSegs RunP.parts
    have hVstart : (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bndCheckV).start
      = (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 paths digest bcG).start := by
      dsimp only [shdU1_runV, classifyRunV]
    have hPhdr : P.hdr = P_eq.hdr := by dsimp only [P, P_eq, shdU1_honestRunP_zk, shdU1_honestRunP]
    have hPinC : P.inC = P_eq.inC := by dsimp only [P, P_eq, shdU1_honestRunP_zk, shdU1_honestRunP]
    have hPoutC : P.outC = P_eq.outC := by dsimp only [P, P_eq, shdU1_honestRunP_zk, shdU1_honestRunP]
    rw [hVstart, hPhdr, hPinC, hPoutC]
    refine proveSegs_congr_u1 (liftH G) _ x c _ _ _ carry0 _ ?_
    refine List.Forall₂.cons (fun _ _ _ _ => rfl) ?_
    refine forall₂_append_u1 (forall₂_map_range_u1 P.blk P_eq.blk 26 fun k hk => ?_)
      (List.Forall₂.cons (fun _ _ _ _ => rfl) List.Forall₂.nil)
    intro bnd' st' cr' t'
    exact (hpm x hx).2 k hk _ x c bnd' st' cr' t'
  rw [hsegEq] at herr
  exact shdU1_refuse_hcover_at tag Lq hL20 key Rp hR hV131072 hinPub hw preA preB check0 paths digest G bcG
    ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hB0 hBk hB26 blkDig epBase P_eq hdig W
    (fun x' hx' => (hpm x' hx').1)
    (hchkA G) (hchkH G) (fun _ _ _ _ e _ he => ⟨e, he⟩)
    (fun x' hx' c' t R hR_inc => by
      rw [shdU1_honestRunWitness_incTables (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
        checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x' hx' (liftH G) c'] at hR_inc
      rw [shdU1_honestRunWitness_TB0 (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
        checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x' hx' c']
      exact (shdU1_inc_arith (Hdr := Hdr) (liftH G) tag Rp hinPub hV131072 embDigest bInRow x' hx'
        (epBase c') (incRndOf c') t R hR_inc).2)
    (fun x' hx' c' k hk t R hR_blk => by
      have hblk := shdU1_honestRunWitness_blkTables (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
        checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x' hx' c' k hk
      rw [hblk] at hR_blk
      rw [shdU1_honestRunWitness_TB (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut
        checkOpening embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf x' hx' c' (k + 1) (by omega)]
      exact shdU1_blk_outClaims_true_uncond (liftH G) tag (shdU1_Pk0 tag ioIn ioOut checkOpening Rp k)
        (shdU1_blkWitnessAt Rp hR hweights hinPub (fun b hb => (hweights b hb).act0) x' hx' k hk)
        (shdU1_bndTableAt Rp hR hweights hinPub (incRndOf c') (blkRndOf c') x' hx' ⟨k, Nat.lt_succ_of_lt hk⟩)
        (shdU1_bndTableAt Rp hR hweights hinPub (incRndOf c') (blkRndOf c') x' hx' ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (shdU1_bndTableAt_spec Rp hR hweights hinPub (incRndOf c') (blkRndOf c') x' hx' ⟨k + 1, Nat.succ_lt_succ hk⟩).rows_len
        (blkRndOf c' ⟨k, hk⟩) t R hR_blk)
    x hx c herr

/-- **Top-level W16R2 `ProductionReadyL` theorem for `shdU1_honestRunP_zk` with concrete verifier hooks
(`shdPreA`, `shdPreB`, `shdCheck0`, `shdDigest`, `shdU1_segPaths`, `shdP_bndCheckPure`,
`checkField shdU1_blkOpenGeom`, `ShieldU1RunReg`)**: discharges ALL completeness, soundness, binding,
refusal-cover, and hook obligations; takes ONLY `W_zk : ShdU1ZKProgWitness` on `shdU1_honestRunP_zk`
(closed in Wave 4's `HonestShieldU1ZKProgInst.lean`). -/
theorem shdU1_honest_productionReadyL_hooks_zk {Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig)
    (policy : ShdPolicy) (reg : ShdRegTables) (regBlkDig : Fin 26 → Dig)
    (w : ClsHdrW) (hwFit : 64 + (w.shape.length + w.params.length + w.chunk.length + 84) ≤ Lq)
    (wholeRunBits : ℕ) (hfloor : policy.minWholeRunBits ≤ wholeRunBits)
    (Rp : ClassifyRunPublicP shieldS0) (hReg : ShieldU1RunReg Rp)
    (refused : ClsStmt (ShdHdr Lq))
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (W_zk : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain w.shape
      (shdU1_runV tag key shdU1_runDomain shdHdrW (shdPreA policy reg) (shdPreB regBlkDig) Rp
        reg.embDigest (embFoldL Rp.inp) 32 reg.wDigest 34
        (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
        (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl))
      (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
        (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
        (shdCheck0 regBlkDig) shdDigest
        epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := ShdHdr Lq) tag epBase).base) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 (shdPreA policy reg) (shdPreB regBlkDig)
        (clsStart shdU1_runDomain key shdHdrW)
        (fun _ => shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32)
        (fun _ => rcIncGeom (shdP_incV tag Rp reg.embDigest (embFoldL Rp.inp) 32) 28)
        (d12aBlockProf (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp)
          (shdU1_sgeom (ShdHdr Lq) (shdU1_Pk0 tag 34 32 (checkField shdU1_blkOpenGeom) Rp))
          (vdChk (shdCheck0 regBlkDig)) shdU1_segPaths shdDigest (fun _ => 38) (fun _ => 14)
          (fun _ _ cl _ => shdP_bndCheckPure cl) (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp reg.wDigest 34 v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp reg.wDigest 34 0) 28)
        (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
          (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
          (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
          (shdCheck0 regBlkDig) shdDigest
          epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin (ShdHdr Lq) tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := ShdHdr Lq) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  shdU1_openShell_res tag Lq hL20 hL64 key Rp hReg.1 shdHdrW (fun hd => hd.wFit)
    (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdU1_segPaths shdDigest
    (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
    reg.embDigest 32 reg.wDigest 34
    (shdU1_honestRunP_zk tag Rp hReg.1 hweights hinPub houtPub
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdCheck0 regBlkDig) shdDigest epBase incRndOf blkRndOf outcRndOf)
    epBase
    (shdU1_runSite tag Lq hL20 key Rp hReg.1 hReg.2 shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)
      34 32 (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig) epBase
      (shdU1_honestRunWitness (Hdr := ShdHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 epBase incRndOf blkRndOf outcRndOf))
    hReg.2 hweights hinPub houtPub
    ⟨shdPreA_honest policy reg regBlkDig w hwFit wholeRunBits hfloor,
     shdPreB_honest reg regBlkDig w hwFit wholeRunBits⟩
    (shdU1_honestRunP_zk_hsegIn tag Lq hL20 key Rp hReg.1 shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused hReg.2 hweights hinPub houtPub
      epBase incRndOf blkRndOf outcRndOf)
    (shdU1_honestRunP_zk_hsegBlk tag Lq hL20 key Rp hReg.1 shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      (shdCheck0 regBlkDig) shdDigest 34 32 (checkField shdU1_blkOpenGeom)
      reg.embDigest 32 reg.wDigest 34 (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused
      hweights hinPub houtPub epBase incRndOf blkRndOf outcRndOf
      (fun k hk _ _ _ _ => shdCheck0_honest reg regBlkDig w hwFit wholeRunBits _ _ k hk)
      shdU1_blk_hgrpA_of_checkOpeningExec shdU1_blk_hgrpH_of_checkOpeningExec)
    (shdU1_honestRunP_zk_hsegOut tag Lq hL20 key Rp hReg.1 shdHdrW (shdPreA policy reg) (shdPreB regBlkDig)
      (shdCheck0 regBlkDig) shdU1_segPaths shdDigest (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32
      (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused hweights hinPub houtPub
      epBase incRndOf blkRndOf outcRndOf)
    (shdU1_refuse_hk tag Lq hL20 key Rp hReg.1 hReg.2 shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)
      34 32 (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig) epBase
      (shdU1_honestRunWitness (Hdr := ShdHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 epBase incRndOf blkRndOf outcRndOf))
    (shdU1_refuse_hδ tag Lq hL20 key Rp hReg.1 hReg.2 shdHdrW (shdHonestHdr reg regBlkDig w hwFit wholeRunBits)
      34 32 (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 (shdBlkDigFn regBlkDig) epBase
      (shdU1_honestRunWitness (Hdr := ShdHdr Lq) tag Rp hReg.1 hweights hinPub houtPub 34 32
        (checkField shdU1_blkOpenGeom) reg.embDigest 32 reg.wDigest 34 epBase incRndOf blkRndOf outcRndOf))
    (shdU1_honestRunP_zk_hcover tag Lq hL20 key Rp hReg.1 hReg.2 hweights hinPub houtPub shdHdrW
      (shdPreA policy reg) (shdPreB regBlkDig) (shdCheck0 regBlkDig) shdU1_segPaths shdDigest
      (fun _ _ cl _ => shdP_bndCheckPure cl) 34 32 (checkField shdU1_blkOpenGeom)
      reg.embDigest 32 reg.wDigest 34 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (shdHonestHdr reg regBlkDig w hwFit wholeRunBits) refused (shdBlkDigFn regBlkDig)
      (shdDigest_honest reg regBlkDig w hwFit wholeRunBits) epBase incRndOf blkRndOf outcRndOf
      (fun _ _ _ e h => ⟨e, h⟩) (fun _ _ _ e h => ⟨e, h⟩))
    (shdU1_O_zk_ideal Rp Lq hL20 tag key shdU1_runDomain w.shape _ _ _ _ _ _ W_zk)

end L69_1ClosureU1

end ZK60.HonestShieldU1

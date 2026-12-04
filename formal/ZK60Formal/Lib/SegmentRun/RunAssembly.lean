/-
D102 Step 6: assemble the already installed W16R2 and productive R13 shells with the new
local refusal proof and the independent conditional-law privacy proof.
Legacy public theorem statements remain the boundary.
-/
import ZK60Formal.Lib.SegmentRun.W16R2Honest
import ZK60Formal.Lib.SegmentRun.W16R2Privacy
import ZK60Formal.Lib.SegmentRun.R13Honest
import ZK60Formal.Lib.SegmentRun.R13Privacy

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

namespace ZK60.Lib.SegmentRun.RunAssembly

open scoped ENNReal BigOperators
open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.Sound ZK60.TokenRun
open ZK60.HonestClassify ZK60.HonestOpen ZK60.HonestOracle ZK60.HonestRun
open ZK60.HonestShield ZK60.HonestShieldU1 ZK60.ProtocolClassify ZK60.ProtocolClassify.RunShapeP
open ZK60.RunShape (ClassifyRunPublicP classifyModelP classifySpecP classifyArithP)
open ZK60.RunShape.Shield (ShieldRun shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Exec.Block (Cm Segment BlockParams)

/-- The installed open obligations, with the original site family:
the local trace refusal proof supplies the cover, while the privacy
adapter proves the ideal law from the existing structured witness. -/
theorem w16_classifyOpenP_via_run {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) (shape : List UInt8)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (hdr : Hdr) (refused : ClsStmt Hdr) (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hpol : preA hdr = .ok () ∧ preB hdr = .ok ())
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 2504 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 2606 14).length = 9)
    (hgrpB : ∀ k, k < 26 → ∀ st cl t, bndCheck st k cl t = .ok () →
      (groupZclaims (cl.map toZClaim) 38 14).length = 2)
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ (G : QB Lq → Dig) s k cl t e, k < 26 → bndCheck s k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e')
    (W_zk : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdU1_segPaths digest bndCheck)
      (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    let P := shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf
    let W := shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf
    let site := shdU1_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase W
    ClassifyOpenP Rp Lq
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdU1_segPaths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site shdP_kOf shdP_δOf shdU1RunErrRes :=
  shdU1_classifyOpenP_shell tag Lq hL20 key shdU1_runDomain hw preA preB Rp hR
    embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
    check0 shdU1_segPaths digest bndCheck
    (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
    epBase
    (shdU1_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    hweights hinPub houtPub hpol
    (shdU1_honestRun_parts tag Lq hL20 key Rp hR hw preA preB check0 digest bndCheck
      ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hdr refused hV131072
      hweights hinPub houtPub epBase incRndOf blkRndOf outcRndOf hCheck0 hgrpA hgrpH hgrpB)
    (shdU1_refuse_hk tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    (shdU1_refuse_hδ tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    (W16R2Honest.witness_hcover_from_trace tag Lq hL20 key Rp hR hV131072 hweights hinPub houtPub hw preA preB
      check0 shdU1_segPaths digest bndCheck ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
      hB0 hBk hB26 hdr refused blkDig hdig epBase incRndOf blkRndOf outcRndOf hchkA hchkH hbnd)
    (W16R2Privacy.w16_O_zk_ideal_via_privacy Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdU1_segPaths digest bndCheck)
      (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base W_zk)

/-- Same boundary as the existing W16R2 production theorem, obtained
by feeding the newly derived open obligations to the old shell. -/
theorem w16_productionReadyL_via_run {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (shape : List UInt8)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (hdr : Hdr) (refused : ClsStmt Hdr) (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hpol : preA hdr = .ok () ∧ preB hdr = .ok ())
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRandU1) (blkRndOf : Coins → Fin 26 → BlkU1Rand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 2504 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 2606 14).length = 9)
    (hgrpB : ∀ k, k < 26 → ∀ st cl t, bndCheck st k cl t = .ok () →
      (groupZclaims (cl.map toZClaim) 38 14).length = 2)
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdU1_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ (G : QB Lq → Dig) s k cl t e, k < 26 → bndCheck s k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e')
    (W_zk : ShdU1ZKProgWitness Rp Lq hL20 tag key shdU1_runDomain shape
      (shdU1_runV tag key shdU1_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdU1_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdU1_segPaths digest bndCheck)
      (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdU1_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdU1_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdU1_sgeom Hdr (shdU1_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) shdU1_segPaths digest (fun _ => 38) (fun _ => 14) bndCheck (shdU1_bndOpen tag 38))
        (fun _ v => shdU1_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdU1_outcV tag Rp wDigest bOutRow 0) 28)
        (shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshU1_productionReadyL_epP_blkEF_zg
    (Hdr := Hdr) (Coins := Coins) (tag := tag) (Lq := Lq) (hL20 := hL20) (hL64 := hL64)
    (key := key) (Rp := Rp) (hR := hR) (hw := hw) (hhdrFit := hhdrFit)
    (preA := preA) (preB := preB) (check0 := check0) (paths := shdU1_segPaths)
    (digest := digest) (bndCheck := bndCheck)
    (ioIn := ioIn) (ioOut := ioOut) (checkOpening := checkOpening)
    (embDigest := embDigest) (bInRow := bInRow) (wDigest := wDigest) (bOutRow := bOutRow)
    (P := shdU1_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
    (epBase := epBase)
    (site := shdU1_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdU1_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    (kOf := shdP_kOf) (δOf := shdP_δOf) (εzk := shdU1RunErrRes)
    (O := w16_classifyOpenP_via_run tag Lq hL20 key shape Rp hR hw preA preB check0 digest bndCheck
      ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hB0 hBk hB26 hdr refused blkDig hdig
      hV131072 hweights hinPub houtPub hpol epBase incRndOf blkRndOf outcRndOf
      hCheck0 hgrpA hgrpH hgrpB hchkA hchkH hbnd W_zk)
    (hzkB := shdU1RunErrRes_hzk)
    (E0b := fun _ _ _ => shdP_zeroRunExt)
    (hV131072 := hV131072)

/-- The installed R13 open obligations use the unchanged guarded prover,
original packed site family, and the independently derived ideal law. -/
theorem r13_classifyOpenP_via_run {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (key : Option Dig) (shape : List UInt8)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldRun Rp)
    (hw : Hdr → ClsHdrW) (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (hdr : Hdr) (refused : ClsStmt Hdr) (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hpol : preA hdr = .ok () ∧ preB hdr = .ok ())
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRand) (blkRndOf : Coins → Fin 26 → BlkRand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 4577 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 4390 14).length = 9)
    (hgrpB : ∀ k, k < 26 → ∀ st cl t, bndCheck st k cl t = .ok () →
      (groupZclaims (cl.map toZClaim) 38 14).length = 2)
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ (G : QB Lq → Dig) s k cl t e, k < 26 → bndCheck s k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e')
    (W_zk : ShdZKProgWitness Rp Lq hL20 tag key shdP_runDomain shape
      (shdP_runV tag key shdP_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdP_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdP_segPaths digest bndCheck)
      (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    let P := shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf
    let W := shdP_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf
    let site := shdP_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase W
    ClassifyOpenP Rp Lq
      (shdP_runV tag key shdP_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdP_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdP_segPaths digest bndCheck)
      P (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn tag epBase) shdP_U site shdP_kOf shdP_δOf shdRunErrRes :=
  shdP_classifyOpenP_shell tag Lq hL20 key shdP_runDomain hw preA preB Rp hR
    embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow (shdP_Pk0 tag ioIn ioOut checkOpening Rp)
    check0 shdP_segPaths digest bndCheck
    (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
    epBase
    (shdP_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdP_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    hweights hinPub houtPub hpol
    (shdP_honestRun_parts tag Lq hL20 key Rp hR hw preA preB check0 digest bndCheck
      ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hdr refused hV131072
      hweights hinPub houtPub epBase incRndOf blkRndOf outcRndOf hCheck0 hgrpA hgrpH hgrpB)
    (shdP_refuse_hk tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdP_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    (shdP_refuse_hδ tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdP_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    (R13Honest.witness_hcover_from_trace tag Lq hL20 key Rp hR hV131072 hweights hinPub houtPub hw preA preB
      check0 shdP_segPaths digest bndCheck ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow
      hB0 hBk hB26 hdr refused blkDig hdig epBase incRndOf blkRndOf outcRndOf hchkA hchkH hbnd)
    (R13Privacy.r13_O_zk_ideal_via_privacy Rp Lq hL20 tag key shdP_runDomain shape
      (shdP_runV tag key shdP_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdP_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdP_segPaths digest bndCheck)
      (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base W_zk)

/-- The unchanged legacy R13 production type, assembled from independently derived run obligations. -/
theorem r13_productionReadyL_via_run {Hdr Coins : Type} [Fintype Coins] [Nonempty Coins] [Inhabited Coins]
    (tag : MTag) (Lq : ℕ) (hL20 : 2 ^ 20 ≤ Lq) (hL64 : Lq < 2 ^ 64)
    (key : Option Dig) (shape : List UInt8)
    (Rp : ClassifyRunPublicP shieldS0) (hR : ShieldRun Rp)
    (hw : Hdr → ClsHdrW)
    (hhdrFit : ∀ hd : Hdr,
      64 + ((hw hd).shape.length + (hw hd).params.length + (hw hd).chunk.length + 84) ≤ Lq)
    (preA preB : Hdr → Except String Unit)
    (check0 : ClsStmt Hdr → ℕ → Except String Unit)
    (digest : ClsStmt Hdr → ℕ → Dig)
    (bndCheck : ClsStmt Hdr → ℕ → List Exec.Block.ZClaim → Tr → Except String Unit)
    (ioIn ioOut : ℕ)
    (checkOpening : (HIn → Dig) → Cm → List Exec.Block.ZClaim → Tr → Except String Unit)
    (embDigest : Dig) (bInRow : ℕ) (wDigest : Dig) (bOutRow : ℕ)
    (hB0 : (bInRow = 32 ∧ ioIn = 34) ∨ (bInRow = 34 ∧ ioIn = 32))
    (hBk : (ioOut = 32 ∧ ioIn = 34) ∨ (ioOut = 34 ∧ ioIn = 32))
    (hB26 : (ioOut = 32 ∧ bOutRow = 34) ∨ (ioOut = 34 ∧ bOutRow = 32))
    (hdr : Hdr) (refused : ClsStmt Hdr) (blkDig : ℕ → Dig)
    (hdig : ∀ r v k, k < 26 → digest (honestStmt hdr r v) k = blkDig k)
    (hV131072 : Rp.inp.V = 131072)
    (hweights : ∀ b ∈ Rp.blks, b.pub.Valid) (hinPub : Rp.inp.Valid) (houtPub : Rp.out.Valid)
    (hpol : preA hdr = .ok () ∧ preB hdr = .ok ())
    (epBase : Coins → EpxSalt 6)
    (incRndOf : Coins → IncRand) (blkRndOf : Coins → Fin 26 → BlkRand) (outcRndOf : Coins → OutcRand)
    (hCheck0 : ∀ k, k < 26 → ∀ G x c, (classifyModelP Rp).admissible x →
      check0 (clsStmtOfP Rp Lq
        (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base G x c) k = .ok ())
    (hgrpA : ∀ H cl t, checkOpening H .a cl t = .ok () → (groupZclaims (cl.map toZClaim) 4577 14).length = 36)
    (hgrpH : ∀ H cl t, checkOpening H .h cl t = .ok () → (groupZclaims (cl.map toZClaim) 4390 14).length = 9)
    (hgrpB : ∀ k, k < 26 → ∀ st cl t, bndCheck st k cl t = .ok () →
      (groupZclaims (cl.map toZClaim) 38 14).length = 2)
    (hchkA : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .a cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_blkOpenGeomA 14 cl t = .error e')
    (hchkH : ∀ (G : QB Lq → Dig) cl t e, checkOpening (liftH G) .h cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_blkOpenGeomH 14 cl t = .error e')
    (hbnd : ∀ (G : QB Lq → Dig) s k cl t e, k < 26 → bndCheck s k cl t = .error e →
      ∃ e', checkOpeningExec (liftH G) shdP_bndOpenGeom 14 cl t = .error e')
    (W_zk : ShdZKProgWitness Rp Lq hL20 tag key shdP_runDomain shape
      (shdP_runV tag key shdP_runDomain hw preA preB Rp embDigest (embFoldL Rp.inp) bInRow wDigest bOutRow
        (shdP_Pk0 tag ioIn ioOut checkOpening Rp) check0 shdP_segPaths digest bndCheck)
      (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
      (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
      (shdP_honestIn (Hdr := Hdr) tag epBase).base) :
    ProductionReadyL (classifyModelP Rp) (classifyArithP Rp)
      (classifyProtocolUExecP Rp Lq 26 preA preB (clsStart shdP_runDomain key hw)
        (fun _ => shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow)
        (fun _ => rcIncGeom (shdP_incV tag Rp embDigest (embFoldL Rp.inp) bInRow) 28)
        (d12aBlockProf (shdP_Pk0 tag ioIn ioOut checkOpening Rp)
          (shdP_sgeom Hdr (shdP_Pk0 tag ioIn ioOut checkOpening Rp))
          (vdChk check0) shdP_segPaths digest (fun _ => 38) (fun _ => 14) bndCheck (cbBndOpen tag 38))
        (fun _ v => shdP_outcV tag Rp wDigest bOutRow v)
        (fun _ => rcOutcGeom (shdP_outcV tag Rp wDigest bOutRow 0) 28)
        (shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
          embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
        (shdP_cin Hdr tag) (le64_of_le20 hL20) (shdP_hr tag hL20)
        (shdP_honestIn (Hdr := Hdr) tag epBase).base 768)
      (classifyLeakP Rp) εcTarget εsTarget εsTarget εzkTarget :=
  sshC_productionReadyL_epP_blkEF_zg
    (Hdr := Hdr) (Coins := Coins) (tag := tag) (Lq := Lq) (hL20 := hL20) (hL64 := hL64)
    (key := key) (Rp := Rp) (hR := hR) (hw := hw) (hhdrFit := hhdrFit)
    (preA := preA) (preB := preB) (check0 := check0) (paths := shdP_segPaths)
    (digest := digest) (bndCheck := bndCheck)
    (ioIn := ioIn) (ioOut := ioOut) (checkOpening := checkOpening)
    (embDigest := embDigest) (bInRow := bInRow) (wDigest := wDigest) (bOutRow := bOutRow)
    (P := shdP_honestRunP tag Rp hR hweights hinPub houtPub hdr refused ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow check0 digest bndCheck epBase incRndOf blkRndOf outcRndOf)
    (epBase := epBase)
    (site := shdP_runSite tag Lq hL20 key Rp hR hV131072 hw hdr ioIn ioOut checkOpening
      embDigest bInRow wDigest bOutRow blkDig epBase
      (shdP_honestRunWitness (Hdr := Hdr) tag Rp hR hweights hinPub houtPub ioIn ioOut checkOpening
        embDigest bInRow wDigest bOutRow epBase incRndOf blkRndOf outcRndOf))
    (kOf := shdP_kOf) (δOf := shdP_δOf) (εzk := shdRunErrRes)
    (O := r13_classifyOpenP_via_run tag Lq hL20 key shape Rp hR hw preA preB check0 digest bndCheck
      ioIn ioOut checkOpening embDigest bInRow wDigest bOutRow hB0 hBk hB26 hdr refused blkDig hdig
      hV131072 hweights hinPub houtPub hpol epBase incRndOf blkRndOf outcRndOf
      hCheck0 hgrpA hgrpH hgrpB hchkA hchkH hbnd W_zk)
    (hzkB := shdRunErrRes_hzk)
    (E0b := fun _ _ _ => shdP_zeroRunExt)
    (hV131072 := hV131072)

/-- The assembly charges the actual site totals and inherits the checked
framed-list shape witness for each profile. These are distinct from a
loaded trained-model fixture. -/
def nonVacuitySpec : NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := W16R2Honest.slotsCharge shdU1_runUsedCount incBudget ≤ εcTarget ∧
    R13Honest.slotsCharge shdP_runUsedCount incBudget ≤ εcTarget
  honestAccepts _ := NonVacuityWitness W16R2Honest.nonVacuitySpec ∧
    NonVacuityWitness R13Honest.nonVacuitySpec

theorem nonVacuity : NonVacuityWitness nonVacuitySpec :=
  ⟨(), ⟨W16R2Honest.usedCharge_le_target, R13Honest.usedCharge_le_target⟩,
    W16R2Honest.nonVacuity, R13Honest.nonVacuity⟩

end ZK60.Lib.SegmentRun.RunAssembly

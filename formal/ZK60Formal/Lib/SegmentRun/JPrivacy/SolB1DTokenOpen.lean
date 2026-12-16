/-
Complete retained token openings from native token views.
The original sample order and repeated columns are preserved.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DPcsProg
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DGlobalValues
import ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Exec.StageV ZK60.HonestShield ZK60.HonestClassify
open ZK60.HonestShieldU1 ZK60.ProtocolClassify
open ZK60.Circuit (GF)
open ZK60.HonestOpen
open ZK60.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge (jTeCoinsToEpx jComplete_token_table_exact)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins jInstallFullSaltedDraws jInstallTowerSalts)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JEndpointPcsSpec JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.ShieldProtocolBridge (AdmissibleFor)
open ZK60.Lib.SegmentRun.JHonest
open NativeWiring (ShieldInstance)
open ZK60.RunShape (classifySpecP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open private fromAdmissible_token_eq from ZK60Formal.Lib.SegmentRun.JPrivacy.CompleteNativeCoinsBridge
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenWeights hiding nonVacuitySpec nonVacuity
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DEncoder (tokenBuildColumn tokenData tokenSource)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DFixedDraws (fpVec fpVec_length sample sample_values)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DClaimChecks (claimParts tokenEpHdrOk_parts)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DPcsProg (pass_ok opening_ok value)

/-- Exact full token opening at the original sample list. -/
noncomputable def openToken (idx : Fin 256 → Fin (2 ^ 11)) (c0 : Block.ZClaim)
    (lams : List Fp2) (tree : MerkleLevels 11) (vw : PcsStdView GF shdP_K shdP_teSpec 256) : Block.OpeningZk :=
  ⟨groupVecsRecon 6 8 [c0] lams (fun _ => vw.1.1 (0 : Fin 1)),
    (List.range (256 + 256)).map (fun k => ofK shdP_U shdP_hbij (rowAt vw.1.2.1 k)),
    List.ofFn fun j : Fin 256 => ofOCol ((idx j).val,
      tokenBuildColumn vw ((SolB1DIndices.complete11 idx).select j), vw.2 (idx j), tree.pathD (idx j).val)⟩

/-- Table-side token opening in the executable opener's original order. -/
noncomputable def tableToken (T : Table) (cl : List Block.ZClaim) (lams prox : List Fp2)
    (idx : Fin 256 → Fin (2 ^ 11)) (tree : MerkleLevels 11) : Block.OpeningZk :=
  ⟨(groupRhosAux 6 (pGroups shdP_epPrm T (cl.map toZClaim)) lams).map
      (fun rho => combVec (256 + 256) rho T.rows),
    combVec (256 + 256) prox T.rows,
    List.ofFn fun j : Fin 256 => ofOCol ((idx j).val, T.cols (idx j).val, T.salts (idx j).val, tree.pathD (idx j).val)⟩

theorem token_salts {Dt : Type}
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true)
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) :
    ((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c).2 = c.2 := by
  dsimp only [auditedTokenData]
  exact SolB1DEncoder.tokenData_salts tokOf idx (tokenWeights cd cm pt prox) _ _ d c

theorem token_table_salt {Hdr : Type} (tag : MTag) (tok : ZK60.RunShape.Shield.shieldS0.Tok → ℕ)
    (c : PcsStdCoins GF shdP_teSpec) (j : ℕ) (hj : j < 2 ^ 11) :
    (shdP_epTable (Hdr := Hdr) tag tok (jTeCoinsToEpx c)).salts j = c.2 ⟨j,hj⟩ := by
  dsimp only [shdP_epTable, jTeCoinsToEpx]
  exact dite_eq_left hj

theorem token_column {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true)
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (j : Fin 256) :
    tokenBuildColumn ((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c)
      ((SolB1DIndices.complete11 idx).select j) =
        (shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)).cols (idx j).val := by
  dsimp only [auditedTokenData]
  exact SolB1DEncoder.tokenData_recovers_column_list (Hdr := Hdr) tag tokOf idx (tokenWeights cd cm pt prox) _ _ d c j

/-- Both full vectors and all sampled salted columns/paths agree with the
native view; the actual claim values are transported only through parts. -/
theorem token_opening {Dt Hdr : Type} (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (idx : Fin 256 → Fin (2 ^ 11)) (cd cm : Fp2) (pt lams prox : List Fp2)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk lams prox 6 3 = true) (hLams : lams.length = 1) (hProx : prox.length = 6)
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (cl : List Block.ZClaim)
    (hparts : cl.map Block.ZClaim.parts = [tokenClaim cd cm pt Fp2.zero].map Block.ZClaim.parts)
    (tree : MerkleLevels 11) :
    tableToken (shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)) cl lams prox idx tree =
      openToken idx (tokenClaim cd cm pt Fp2.zero) lams tree
        ((auditedTokenData tokOf idx cd cm pt lams prox hhdr haud).view d c) := by
  let T := shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)
  let D := auditedTokenData tokOf idx cd cm pt lams prox hhdr haud
  have hrows : T.rows.length = 6 := shdP_epTable_rows_length (Hdr := Hdr) tag (tokOf d) _
  have hgs : ((groupZclaims ([tokenClaim cd cm pt Fp2.zero].map toZClaim) 6 8).map (fun x => x.2.length)).sum = lams.length := by
    rw [hLams]
    rfl
  apply SolB1DAHOpen.opening_eq
  · dsimp only [tableToken,openToken,pGroups]
    rw [hrows]
    exact groupRhosAux_combVec_of_claimVecs 6 8 cl [tokenClaim cd cm pt Fp2.zero] hparts T.rows hrows lams hgs
      (fun _ => (D.view d c).1.1 (0 : Fin 1))
      (fun i k hk => by
        have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
        simp only [hi,List.getElem_cons_zero]
        exact auditedTokenData_claim_vector (Hdr := Hdr) tag tokOf idx cd cm pt lams prox hhdr haud Fp2.zero d c k hk)
  · change combVec (256 + 256) prox T.rows =
      (List.range (256 + 256)).map (fun k => ofK shdP_U shdP_hbij (rowAt (D.view d c).1.2.1 k))
    refine List.ext_getElem (by rw [combVec_length,List.length_map,List.length_range]) fun k hk1 hk2 => ?_
    rw [combVec_length] at hk1
    have hget : (combVec (256 + 256) prox T.rows)[k]'(by rw [combVec_length]; exact hk1) = combAt prox T.rows k := by
      have h := combVec_getD (256 + 256) prox T.rows k hk1
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw [combVec_length];exact hk1),Option.getD_some] at h
      exact h
    rw [hget]
    simp only [List.getElem_map,List.getElem_range]
    have hcan : (combAt prox T.rows k).Canon :=
      (combVec_canon_len (256 + 256) prox T.rows).2 _ (by rw [← hget];exact List.getElem_mem _)
    exact fp2_eq_ofK hcan (auditedTokenData_proximity_vector (Hdr := Hdr) tag tokOf idx cd cm pt lams prox hhdr haud hProx d c k hk1)
  · change (List.ofFn fun j : Fin 256 => ofOCol ((idx j).val,T.cols (idx j).val,T.salts (idx j).val,tree.pathD (idx j).val)) = _
    congr 1
    funext j
    rw [token_column (Hdr := Hdr) tag tokOf idx cd cm pt lams prox hhdr haud d c j,
      token_salts tokOf idx cd cm pt lams prox hhdr haud d c,
      token_table_salt (Hdr := Hdr) tag (tokOf d) c (idx j).val (idx j).isLt]

/-- Bounded token samples at the exact fixed-program squeeze cursor. -/
def tokenIndices (v : ℕ → Dig) (base : ℕ) : Fin 256 → Fin (2 ^ 11) :=
  sample (idxsOf 11 v base) (idxsOf_length 11 v base) (idxsOf_lt 11 v base)

theorem tokenIndices_values (v : ℕ → Dig) (base : ℕ) :
    List.ofFn (fun j => (tokenIndices v base j).val) = idxsOf 11 v base :=
  sample_values _ _ _

theorem value_tableToken (T : Table) (tree : MerkleLevels 11) (cl : List Block.ZClaim)
    (v : ℕ → Dig) (base : ℕ) :
    value shdP_epPrm 11 6 1 1 T tree cl v base =
      tableToken T cl (fpVec v base 1) (fpVec v (base + 1) 6) (tokenIndices v (base + 9)) tree := by
  refine SolB1DAHOpen.opening_eq _ _ ?_ ?_ ?_
  · dsimp only [value,tableToken]
    rfl
  · dsimp only [value,tableToken]
    rfl
  dsimp only [value,tableToken]
  have hi := tokenIndices_values v (base + 9)
  have hm := congrArg (List.map (fun j => ofOCol (j,T.cols j,T.salts j,tree.pathD j))) hi
  rw [List.map_ofFn] at hm
  change (idxOf shdP_epPrm.nn shdP_epPrm.nQ ((List.range 64).map (fun k => v (base + 9 + k)))).map
    (fun j => ofOCol (j,T.cols j,T.salts j,tree.pathD j)) = _
  rw [idxsOf_epPrm]
  exact hm.symm

/-- Accepted actual token PProg supplies the native header and proximity guards.
Only generated claim parts are temporary; private claim values are arbitrary. -/
theorem programme_guards {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (T : Table) (tree : MerkleLevels 11) (active : Bool) (cl : List Block.ZClaim)
    (cd cm : Fp2) (pt : List Fp2)
    (hp : claimParts cl = claimParts [tokenClaim cd cm pt Fp2.zero])
    (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom T tree active
      (tokenEpHdrOk cl 1 256) cl t).res H v base).1 = some o) :
    tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true ∧
      openingAuditOk (fpVec v base 1) (fpVec v (base + 1) 6) 6 3 = true := by
  have ho := opening_ok hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom T tree active (tokenEpHdrOk cl 1 256) cl t H v base o hok
  have hg := pass_ok shdP_epPrm 6 1 1 shdP_epOpenGeom T active (tokenEpHdrOk cl 1 256) cl v base ho.1
  have hh := hg.2.1
  rw [tokenEpHdrOk_parts cl [tokenClaim cd cm pt Fp2.zero] hp 1 256] at hh
  exact ⟨hh,hg.2.2.2.2⟩

/-- Native token data from the actual fixed-answer opener; all guard inputs
are discharged, and the counts remain exactly256. -/
noncomputable def programmeData {Dt : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (T : Table) (tree : MerkleLevels 11) (active : Bool) (cl : List Block.ZClaim)
    (cd cm : Fp2) (pt : List Fp2)
    (hp : claimParts cl = claimParts [tokenClaim cd cm pt Fp2.zero])
    (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom T tree active
      (tokenEpHdrOk cl 1 256) cl t).res H v base).1 = some o) : PcsStdData GF shdP_K Dt shdP_teSpec 256 :=
  let hg := programme_guards hL key T tree active cl cd cm pt hp t H v base o hok
  auditedTokenData tokOf (tokenIndices v (base + 9)) cd cm pt (fpVec v base 1) (fpVec v (base + 1) 6) hg.1 hg.2

theorem programmeData_normal {Dt : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (T : Table) (tree : MerkleLevels 11) (active : Bool) (cl : List Block.ZClaim)
    (cd cm : Fp2) (pt : List Fp2)
    (hp : claimParts cl = claimParts [tokenClaim cd cm pt Fp2.zero])
    (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom T tree active
      (tokenEpHdrOk cl 1 256) cl t).res H v base).1 = some o)
    (hhdr : tokenEpHdrOk [tokenClaim cd cm pt Fp2.zero] 1 256 = true)
    (haud : openingAuditOk (fpVec v base 1) (fpVec v (base + 1) 6) 6 3 = true) :
    programmeData hL key tokOf T tree active cl cd cm pt hp t H v base o hok =
      auditedTokenData tokOf (tokenIndices v (base + 9)) cd cm pt (fpVec v base 1) (fpVec v (base + 1) 6) hhdr haud := by
  dsimp only [programmeData]

/-- Exact native value of the original fixed-answer token opener. No separate
header, proximity guard, sample-index or vector-length premise is exposed. -/
theorem programme_opening {Dt Hdr : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig) (tag : MTag)
    (tokOf : Dt → (ZK60.RunShape.Shield.shieldS0.Tok → ℕ))
    (d : Dt) (c : PcsStdCoins GF shdP_teSpec) (tree : MerkleLevels 11) (active : Bool) (cl : List Block.ZClaim)
    (cd cm : Fp2) (pt : List Fp2)
    (hp : claimParts cl = claimParts [tokenClaim cd cm pt Fp2.zero])
    (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : ((openingAuditFixedProg L hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom
      (shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)) tree active
      (tokenEpHdrOk cl 1 256) cl t).res H v base).1 = some o) :
    let T := shdP_epTable (Hdr := Hdr) tag (tokOf d) (jTeCoinsToEpx c)
    let D := programmeData hL key tokOf T tree active cl cd cm pt hp t H v base o hok
    o = openToken (tokenIndices v (base + 9)) (tokenClaim cd cm pt Fp2.zero) (fpVec v base 1) tree (D.view d c) := by
  intro T D
  have hg := programme_guards hL key T tree active cl cd cm pt hp t H v base o hok
  have hv := (opening_ok hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom T tree active (tokenEpHdrOk cl 1 256) cl t H v base o hok).2
  have ht := value_tableToken T tree cl v base
  have hn := token_opening (Hdr := Hdr) tag tokOf (tokenIndices v (base + 9)) cd cm pt
    (fpVec v base 1) (fpVec v (base + 1) 6) hg.1 hg.2 (fpVec_length v base 1) (fpVec_length v (base + 1) 6) d c cl hp tree
  have hd : D = auditedTokenData tokOf (tokenIndices v (base + 9)) cd cm pt (fpVec v base 1) (fpVec v (base + 1) 6) hg.1 hg.2 :=
    programmeData_normal hL key tokOf T tree active cl cd cm pt hp t H v base o hok hg.1 hg.2
  rw [hd]
  exact hv.trans (ht.trans hn)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin ZK60.J.blocks → JBlkFirstRung} {tB : Fin ZK60.J.blocks → JBlkTailChain}

theorem sourcePads_token {E : JEndpointPcsSpec}
    (d : ShieldSample.Draws) (z : NativeSourceAndTrace.JNativeL1Coins E rJ tJ rB tB) :
    (DeployedV2.jInstallSourcePads d z).token = d.token := by
  dsimp only [DeployedV2.jInstallSourcePads]

/-- Exact token table at the ACTUAL full-salted v2 source-pad installer. -/
theorem sampled_token_table (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (d : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB) :
    (ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)).token =
      shdP_epTable (Hdr := Unit) P.stageTag tok (jTeCoinsToEpx cs.1.1.1.1) := by
  have hh := jComplete_token_table_exact P hR hw hi ho tok hv (jInstallTowerSalts d cs.2) cs.1
  have ht : (DeployedV2.jInstallFullSaltedDrawsS d cs).token = (jInstallFullSaltedDraws d cs).token :=
    sourcePads_token _ cs.1.1
  have he : (ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS d cs)).token =
      (ShieldSample.fromAdmissible P hR hw hi ho tok hv (jInstallFullSaltedDraws d cs)).token := by
    rw [fromAdmissible_token_eq,fromAdmissible_token_eq]
    exact congrArg (fun r => shdP_epTable (Hdr := Unit) P.stageTag tok r) ht
  exact he.trans hh.1

/-- The ACTUAL full-salted native sample's token opening has the exact native
view value. Generated ordinary claim parts remain the named intermediate
input for the subsequent accepted-cursor provenance proof. -/
theorem full_programme_opening {L : ℕ} (hL : 2 ^ 20 ≤ L) (key : Option Dig)
    (P : ShieldInstance) (hR : ShieldU1Run P.statement)
    (hw : ∀ b ∈ P.statement.blks, b.pub.Valid) (hi : P.statement.inp.Valid) (ho : P.statement.out.Valid)
    (tok : shieldS0.Tok → ℕ) (hv : classifySpecP P.statement tok = some P.verdict)
    (dBase : ShieldSample.Draws) (cs : JFullSaltedCoins rJ tJ rB tB)
    (tree : MerkleLevels 11) (active : Bool) (cl : List Block.ZClaim)
    (cd cm : Fp2) (pt : List Fp2)
    (hp : claimParts cl = claimParts [tokenClaim cd cm pt Fp2.zero])
    (t : Tr) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (o : Block.OpeningZk)
    (hok : let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS dBase cs)
      ((openingAuditFixedProg L hL key shdP_epPrm 11 1 6 1 shdP_epOpenGeom s.token tree active
        (tokenEpHdrOk cl 1 256) cl t).res H v base).1 = some o) :
    let s := ShieldSample.fromAdmissible P hR hw hi ho tok hv (DeployedV2.jInstallFullSaltedDrawsS dBase cs)
    let y : AdmissibleFor P.statement P.verdict := ⟨tok,hv⟩
    let D := programmeData hL key (fun y : AdmissibleFor P.statement P.verdict => y.val)
      s.token tree active cl cd cm pt hp t H v base o hok
    o = openToken (tokenIndices v (base + 9)) (tokenClaim cd cm pt Fp2.zero) (fpVec v base 1) tree (D.view y cs.1.1.1.1) := by
  intro s y D
  let tokOf := fun y : AdmissibleFor P.statement P.verdict => y.val
  let T := shdP_epTable (Hdr := Unit) P.stageTag tok (jTeCoinsToEpx cs.1.1.1.1)
  have hg := programme_guards hL key s.token tree active cl cd cm pt hp t H v base o hok
  have ht := sampled_token_table P hR hw hi ho tok hv dBase cs
  have hn := hok
  dsimp only at hn
  rw [ht] at hn
  let DN := programmeData hL key tokOf T tree active cl cd cm pt hp t H v base o hn
  have hoN : o = openToken (tokenIndices v (base + 9)) (tokenClaim cd cm pt Fp2.zero) (fpVec v base 1) tree (DN.view y cs.1.1.1.1) :=
    programme_opening (Hdr := Unit) hL key P.stageTag tokOf y cs.1.1.1.1 tree active cl cd cm pt hp t H v base o hn
  have ha : D = auditedTokenData tokOf (tokenIndices v (base + 9)) cd cm pt (fpVec v base 1) (fpVec v (base + 1) 6) hg.1 hg.2 :=
    programmeData_normal hL key tokOf s.token tree active cl cd cm pt hp t H v base o hok hg.1 hg.2
  have hb : DN = auditedTokenData tokOf (tokenIndices v (base + 9)) cd cm pt (fpVec v base 1) (fpVec v (base + 1) 6) hg.1 hg.2 :=
    programmeData_normal hL key tokOf T tree active cl cd cm pt hp t H v base o hn hg.1 hg.2
  have he : D = DN := ha.trans hb.symm
  exact hoN.trans (congrArg (fun B : PcsStdData GF shdP_K (AdmissibleFor P.statement P.verdict) shdP_teSpec 256 =>
    openToken (tokenIndices v (base + 9)) (tokenClaim cd cm pt Fp2.zero) (fpVec v base 1) tree (B.view y cs.1.1.1.1)) he.symm)

theorem openToken_indices (idx : Fin 256 → Fin (2 ^ 11)) (c0 : Block.ZClaim)
    (lams : List Fp2) (tree : MerkleLevels 11) (vw : PcsStdView GF shdP_K shdP_teSpec 256) :
    (openToken idx c0 lams tree vw).columns.map Block.Column.j = List.ofFn (fun j : Fin 256 => (idx j).val) := by
  simp only [openToken,List.map_ofFn,ofOCol]
  apply congrArg List.ofFn
  funext j
  rfl

open SolB1DFixedDraws (fixtureAnswers fixtureTr)

open SolB1DTreeValues (fixtureTokenCoins)

@[irreducible] noncomputable def fixtureTokenTable : Table :=
  shdP_epTable (Hdr := Unit) SolB1DEncoder.fixtureTag AdmTokSJ.admTokS (jTeCoinsToEpx fixtureTokenCoins)

theorem fixture_token_rows : fixtureTokenTable.rows.length = 6 := by
  unfold fixtureTokenTable
  exact shdP_epTable_rows_length (Hdr := Unit) _ _ _

def fixtureTokenClaim : Block.ZClaim := tokenClaim fixtureCd fixtureCm fixturePoint Fp2.zero

theorem fixture_programme_pass : SolB1DPcsProg.pass shdP_epPrm 6 1 1 shdP_epOpenGeom fixtureTokenTable true
    (tokenEpHdrOk [fixtureTokenClaim] 1 256) [fixtureTokenClaim] fixtureAnswers 38 = true := by
  have hcount := SolB1DPcsProg.pGroups_member_count shdP_epPrm fixtureTokenTable [fixtureTokenClaim]
  have hgroups : (pGroups shdP_epPrm fixtureTokenTable ([fixtureTokenClaim].map toZClaim)).length = 1 := by
    unfold pGroups
    rw [fixture_token_rows]
    rfl
  have hg := SolB1DCheckDraws.checkToken_mrun_ok (L := 64) (by decide) fixtureAnswers
    [fixtureTokenClaim] 1 256 fixtureTr 38 [] SolB1DCheckDraws.fixture_token_accept
  unfold SolB1DPcsProg.pass
  rw [hg.1,hcount,hgroups]
  simpa only [List.length_singleton,Bool.true_and,decide_true,shdP_epOpenGeom,epMaskRows] using hg.2.1

theorem fixture_programme_accept (tree : MerkleLevels 11) :
    ((openingAuditFixedProg (2 ^ 20) (by decide) none shdP_epPrm 11 1 6 1 shdP_epOpenGeom fixtureTokenTable tree true
      (tokenEpHdrOk [fixtureTokenClaim] 1 256) [fixtureTokenClaim] fixtureTr).res (fun _ => zeroDig) fixtureAnswers 38).1 =
      some (value shdP_epPrm 11 6 1 1 fixtureTokenTable tree [fixtureTokenClaim] fixtureAnswers 38) := by
  rw [SolB1DPcsProg.opening_value (by decide),fixture_programme_pass,ite_eq_left rfl]

theorem fixture_zero_scalar_refuses (tree : MerkleLevels 11) :
    ((openingAuditFixedProg (2 ^ 20) (by decide) none shdP_epPrm 11 1 6 1 shdP_epOpenGeom fixtureTokenTable tree true
      (tokenEpHdrOk [fixtureTokenClaim] 1 256) [fixtureTokenClaim] fixtureTr).res (fun _ => zeroDig) (fun _ => zeroDig) 38).1 = none := by
  have hf : SolB1DPcsProg.pass shdP_epPrm 6 1 1 shdP_epOpenGeom fixtureTokenTable true
      (tokenEpHdrOk [fixtureTokenClaim] 1 256) [fixtureTokenClaim] (fun _ => zeroDig) 38 = false := by
    have hcount := SolB1DPcsProg.pGroups_member_count shdP_epPrm fixtureTokenTable [fixtureTokenClaim]
    have hgroups : (pGroups shdP_epPrm fixtureTokenTable ([fixtureTokenClaim].map toZClaim)).length = 1 := by
      unfold pGroups
      rw [fixture_token_rows]
      rfl
    unfold SolB1DPcsProg.pass
    rw [show tokenEpHdrOk [fixtureTokenClaim] 1 256 = true from fixture_header,hcount,hgroups]
    decide +kernel
  rw [SolB1DPcsProg.opening_value (by decide),hf,ite_eq_right Bool.false_ne_true]

noncomputable def fixtureTokenData : PcsStdData GF shdP_K Unit shdP_teSpec 256 :=
  auditedTokenData (fun _ => AdmTokSJ.admTokS) (fun _ => 0) fixtureCd fixtureCm fixturePoint
    [Fp2.one] fixtureProx fixture_header fixture_audit

theorem fixture_opening (tree : MerkleLevels 11) :
    tableToken (shdP_epTable (Hdr := Unit) SolB1DEncoder.fixtureTag AdmTokSJ.admTokS (jTeCoinsToEpx fixtureTokenCoins))
      [fixtureTokenClaim] [Fp2.one] fixtureProx (fun _ => 0) tree =
      openToken (fun _ => 0) fixtureTokenClaim [Fp2.one] tree (fixtureTokenData.view () fixtureTokenCoins) :=
  token_opening (Hdr := Unit) SolB1DEncoder.fixtureTag (fun _ : Unit => AdmTokSJ.admTokS) (fun _ => 0)
    fixtureCd fixtureCm fixturePoint [Fp2.one] fixtureProx fixture_header fixture_audit (by decide) (by decide)
    () fixtureTokenCoins [fixtureTokenClaim] rfl tree

theorem fixture_token_repeats (tree : MerkleLevels 11) :
    ¬ ((openToken (fun _ => 0) fixtureTokenClaim [Fp2.one] tree (fixtureTokenData.view () fixtureTokenCoins)).columns.map Block.Column.j).Nodup := by
  have he := openToken_indices (fun _ => 0) fixtureTokenClaim [Fp2.one] tree (fixtureTokenData.view () fixtureTokenCoins)
  intro hn
  have h0 : (List.ofFn (fun _ : Fin 256 => (0 : ℕ))).Nodup := Eq.mp (congrArg List.Nodup he) hn
  have hi := List.nodup_ofFn.mp h0
  exact (by decide : (0 : Fin 256) ≠ 1) (hi (a₁ := 0) (a₂ := 1) rfl)

/-- The actual token opener accepts a concrete native table and rejects zero
scalar answers; complete native recovery retains all repeated samples.
This is token-phase non-vacuity, not a complete production serving vector. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := classifySpecP AdmTokSJ.admRunS AdmTokSJ.admTokS = some 0 ∧
    tokenEpHdrOk [fixtureTokenClaim] 1 256 = true ∧ openingAuditOk [Fp2.one] fixtureProx 6 3 = true
  honestAccepts _ := (∀ tree : MerkleLevels 11,
    ((openingAuditFixedProg (2 ^ 20) (by decide) none shdP_epPrm 11 1 6 1 shdP_epOpenGeom fixtureTokenTable tree true
      (tokenEpHdrOk [fixtureTokenClaim] 1 256) [fixtureTokenClaim] fixtureTr).res (fun _ => zeroDig) fixtureAnswers 38).1 =
      some (value shdP_epPrm 11 6 1 1 fixtureTokenTable tree [fixtureTokenClaim] fixtureAnswers 38)) ∧
    (∀ tree : MerkleLevels 11,
      ((openingAuditFixedProg (2 ^ 20) (by decide) none shdP_epPrm 11 1 6 1 shdP_epOpenGeom fixtureTokenTable tree true
        (tokenEpHdrOk [fixtureTokenClaim] 1 256) [fixtureTokenClaim] fixtureTr).res (fun _ => zeroDig) (fun _ => zeroDig) 38).1 = none) ∧
    (∀ tree : MerkleLevels 11,
      tableToken (shdP_epTable (Hdr := Unit) SolB1DEncoder.fixtureTag AdmTokSJ.admTokS (jTeCoinsToEpx fixtureTokenCoins))
        [fixtureTokenClaim] [Fp2.one] fixtureProx (fun _ => 0) tree =
        openToken (fun _ => 0) fixtureTokenClaim [Fp2.one] tree (fixtureTokenData.view () fixtureTokenCoins)) ∧
    (∀ tree : MerkleLevels 11,
      ¬ ((openToken (fun _ => 0) fixtureTokenClaim [Fp2.one] tree (fixtureTokenData.view () fixtureTokenCoins)).columns.map Block.Column.j).Nodup)

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨AdmTokSJ.admTokS_admissible,fixture_header,fixture_audit⟩,
    fixture_programme_accept,fixture_zero_scalar_refuses,fixture_opening,fixture_token_repeats⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DTokenOpen

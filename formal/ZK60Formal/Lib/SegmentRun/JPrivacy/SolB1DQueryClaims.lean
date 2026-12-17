/-
Original routed slot queries remain in the final accumulated claims.
The selected source table is recorded separately; every other table is pushed.
-/
import ZK60Formal.Lib.SegmentRun.JPrivacy.SolB1DTotalReaders
import ZK60Formal.Lib.SegmentRun.JHonest.AuditJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.ZkSD2Def

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace ZK60.Lib.SegmentRun.JPrivacy.SolB1DQueryClaims

open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.StageV ZK60.HonestShield ZK60.ZKHonest ZK60.ZKW16
open ZK60.J ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Lib.SegmentRun.JPrivacy.QLTopB (cCfg)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageProg (jIncP0)
open ZK60.HonestClassify (SlotData)
open ZK60.Lib.SegmentRun.JHonest
open OwnedSchedule (SlotCursor)
open AuditJ (pushedPrivs Built)
open ClaimKeyJ (recB)
open ZK60.J.Blk (jSlotClaims ioLane recordOf)
open ZK60.Lib.SegmentRun.JPrivacy.B1StageOps (ownedSlotStepProg ownedSlotsFixedProg)

/-- The original push appends to its own commitment and preserves all others. -/
theorem claims_get_push (cl : Claims4) (cm dst : Block.Cm) (z : Block.ZClaim) :
    (cl.push cm z).get dst = cl.get dst ++ (if cm = dst then [z] else []) := by
  cases cm <;> cases dst <;> simp [Claims4.push, Claims4.get]

/-- The unrecorded branch is exactly the original claim push. -/
theorem routed_unrecorded (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2)
    (p : Priv) (tabs : List Tab) (k : ℕ) (cl : Claims4) (rs : List (Lane × TermClaim))
    (hn : recB sel p = false) :
    jSlotClaims P sel rho es terms (.priv p :: tabs) k cl rs =
      jSlotClaims P sel rho es terms tabs (k + 1)
        (cl.push p.cm (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound)
          (terms.getD k Fp2.zero))) rs := by
  cases sel with
  | none => rfl
  | some lane =>
    have hn' : ioLane p.cm ≠ some lane := by simpa only [recB, decide_eq_false_iff_not] using hn
    simp only [jSlotClaims, hn', ↓reduceIte]

/-- A successful selected-record branch changes no accumulated claim. -/
theorem routed_recorded (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2)
    (p : Priv) (tabs : List Tab) (k : ℕ) (cl cl' : Claims4) (rs rs' : List (Lane × TermClaim))
    (hr : recB sel p = true)
    (h : jSlotClaims P sel rho es terms (.priv p :: tabs) k cl rs = .ok (cl',rs')) :
    ∃ lane tc, sel = some lane ∧
      jSlotClaims P sel rho es terms tabs (k + 1) cl (rs ++ [(lane,tc)]) = .ok (cl',rs') := by
  cases sel with
  | none => cases hr
  | some lane =>
    have hi : ioLane p.cm = some lane := by simpa only [recB, decide_eq_true_eq] using hr
    simp only [jSlotClaims, hi, ↓reduceIte] at h
    cases ht : recordOf p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero) with
    | none => rw [ht] at h; cases h
    | some tc => rw [ht] at h; exact ⟨lane,tc,rfl,h⟩

/-- Every existing claim survives the actual routed claim processor,
including INP/OUT and selected-record branches. -/
theorem routed_claims_mono (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl cl' : Claims4) (rs rs' : List (Lane × TermClaim)),
      jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl',rs') →
      ∀ cm z, z ∈ cl.get cm → z ∈ cl'.get cm
  | [], _, _, _, _, _, h => by cases h; exact fun _ _ hz => hz
  | .eq _ _ :: tabs, k, cl, cl', rs, rs', h => routed_claims_mono P sel rho es terms tabs k cl cl' rs rs' h
  | .pub _ :: tabs, k, cl, cl', rs, rs', h => routed_claims_mono P sel rho es terms tabs k cl cl' rs rs' h
  | .priv p :: tabs, k, cl, cl', rs, rs', h => by
    cases hr : recB sel p with
    | true =>
      obtain ⟨lane,tc,_,ht⟩ := routed_recorded P sel rho es terms p tabs k cl cl' rs rs' hr h
      exact routed_claims_mono P sel rho es terms tabs (k + 1) cl cl' _ rs' ht
    | false =>
      rw [routed_unrecorded P sel rho es terms p tabs k cl rs hr] at h
      intro cm z hz
      exact routed_claims_mono P sel rho es terms tabs (k + 1) _ cl' rs rs' h cm z
        (Claims4.get_push_mono cl p.cm cm _ z hz)

/-- Every unrecorded private table contributes its ordinary built claim to
the final routed list, at any of the four commitments. -/
theorem routed_query_member (P : BlockParams) (sel : Option Lane) (rho es terms : List Fp2) :
    ∀ (tabs : List Tab) (k : ℕ) (cl cl' : Claims4) (rs rs' : List (Lane × TermClaim)),
      jSlotClaims P sel rho es terms tabs k cl rs = .ok (cl',rs') →
      ∀ cm p, p ∈ pushedPrivs sel cm tabs → ∃ z ∈ cl'.get cm, Built P rho es p z
  | [], _, _, _, _, _, _ => by intro cm p hp; cases hp
  | .eq _ _ :: tabs, k, cl, cl', rs, rs', h => routed_query_member P sel rho es terms tabs k cl cl' rs rs' h
  | .pub _ :: tabs, k, cl, cl', rs, rs', h => routed_query_member P sel rho es terms tabs k cl cl' rs rs' h
  | .priv p :: tabs, k, cl, cl', rs, rs', h => by
    cases hr : recB sel p with
    | true =>
      obtain ⟨lane,tc,_,ht⟩ := routed_recorded P sel rho es terms p tabs k cl cl' rs rs' hr h
      intro cm q hq
      simp only [pushedPrivs, hr, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hq
      exact routed_query_member P sel rho es terms tabs (k + 1) cl cl' _ rs' ht cm q hq
    | false =>
      rw [routed_unrecorded P sel rho es terms p tabs k cl rs hr] at h
      intro cm q hq
      simp only [pushedPrivs, hr, Bool.not_false, Bool.true_and, List.mem_append] at hq
      rcases hq with hq | hq
      · by_cases hc : p.cm = cm
        · simp only [hc, decide_true, ↓reduceIte, List.mem_singleton] at hq
          subst q
          let z := buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) (terms.getD k Fp2.zero)
          refine ⟨z,?_,⟨_,rfl⟩⟩
          apply routed_claims_mono P sel rho es terms tabs (k + 1) _ cl' rs rs' h cm z
          rw [← hc]
          exact Claims4.get_push_self cl p.cm z
        · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at hq
          cases hq
      · exact routed_query_member P sel rho es terms tabs (k + 1) _ cl' rs rs' h cm q hq

/-- Built claim parts do not depend on the private terminal value. -/
theorem built_query_parts (P : BlockParams) (rho es : List Fp2) (p : Priv) (z : Block.ZClaim)
    (hb : Built P rho es p z) :
    z.parts = (buildClaim P p (claimPoint p rho) (oneMinusProd es) (maskCoef es p.extRound) Fp2.zero).parts := by
  obtain ⟨v,rfl⟩ := hb
  rfl

/-- Every original successful owned step preserves all earlier queries. -/
theorem owned_step_claims_mono {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some out)
    (cm : Block.Cm) (z : Block.ZClaim) (hz : z ∈ cur.acc.claims.get cm) : z ∈ out.2.acc.claims.get cm := by
  obtain ⟨rc,df,new,_,_,_,hc⟩ := SolB1DTokenClaim.owned_step_claims hL P elog sel D prepared stage beta gamma alpha
    s active cur H v base out h
  exact routed_claims_mono (atLog P (elog s)) (sel s) rc.rho rc.es rc.terms df.tabs 0 cur.acc.claims out.2.acc.claims [] new hc cm z hz

/-- Every original successful loop preserves all earlier queries. -/
theorem owned_loop_claims_mono {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (n : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (base : ℕ)
    (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 = some (sps,last))
    (cm : Block.Cm) (z : Block.ZClaim) (hz : z ∈ cur.acc.claims.get cm) : z ∈ last.acc.claims.get cm := by
  exact SolB1DTokenClaim.loop_invariant hL P elog sel D prepared stage beta gamma alpha H v
    (fun _ q => z ∈ q.acc.claims.get cm)
    (fun i act q b sp next hs hm => owned_step_claims_mono hL P elog sel D prepared stage beta gamma alpha i act q H v b (sp,next) hs cm z hm)
    n active s cur base sps last hz h


/-- Every indexed slot of a successful original fixed-answer loop has an
actual successful step whose claims survive to the same final cursor. -/
theorem owned_loop_visit {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) :
    ∀ n active s cur base sps last j, j < n →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 = some (sps,last) →
      ∃ (before after : SlotCursor) (sp : SlotProof) (b : ℕ) (act : Bool),
        ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha (s + j) act before).res H v b).1 = some (sp,after) ∧
        ∀ cm z, z ∈ after.acc.claims.get cm → z ∈ last.acc.claims.get cm
  | 0, _, _, _, _, _, _, _, hj, _ => by omega
  | n + 1, active, s, cur, base, sps, last, j, hj, h => by
    obtain ⟨sp,next,tail,hs,ht⟩ := SolB1DMaskTerms.owned_loop_mask_cons hL P elog sel D prepared stage beta gamma alpha
      n active s cur H v base sps last h
    cases j with
    | zero =>
      refine ⟨cur,next,sp,base,active,?_,?_⟩
      · simpa only [Nat.add_zero] using hs
      · intro cm z hz
        exact owned_loop_claims_mono hL P elog sel D prepared stage beta gamma alpha H v
          n true (s + 1) next (base + slotFixedLen P s) tail last ht cm z hz
    | succ j =>
      obtain ⟨before,after,sp',b,act,hstep,hmem⟩ :=
        owned_loop_visit hL P elog sel D prepared stage beta gamma alpha H v
          n true (s + 1) next (base + slotFixedLen P s) tail last j (by omega) ht
      refine ⟨before,after,sp',b,act,?_,hmem⟩
      simpa only [Nat.add_succ, Nat.succ_add] using hstep

/-- At every indexed original slot, each unrecorded private-table query's
parts occur in the final accumulator. The reference-membership condition
is thereby reduced to original execution, never added as a final premise. -/
theorem owned_loop_query_parts {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (n : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (base : ℕ)
    (sps : List SlotProof) (last : SlotCursor) (j : ℕ) (hj : j < n)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 = some (sps,last)) :
    ∃ (before after : SlotCursor) (sp : SlotProof) (b : ℕ) (act : Bool) (rc : SlotRec) (df : SlotDef),
      ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha (s + j) act before).res H v b).1 = some (sp,after) ∧
      (atLog P (elog (s + j))).define (s + j) (histOf beta gamma alpha before.recs) rc.draws = .ok df ∧
      rc.draws.length = (atLog P (elog (s + j))).draws (s + j) ∧ (∀ d ∈ rc.draws, d.Canon) ∧
      ∀ cm p, p ∈ pushedPrivs (sel (s + j)) cm df.tabs →
        ∃ z ∈ last.acc.claims.get cm,
          z.parts = (buildClaim (atLog P (elog (s + j))) p (claimPoint p rc.rho)
            (oneMinusProd rc.es) (maskCoef rc.es p.extRound) Fp2.zero).parts := by
  obtain ⟨before,after,sp,b,act,hs,hm⟩ :=
    owned_loop_visit hL P elog sel D prepared stage beta gamma alpha H v n active s cur base sps last j hj h
  obtain ⟨rc,df,new,hd,hlen,hcanon,hc⟩ := SolB1DTokenClaim.owned_step_claims hL P elog sel D prepared stage beta gamma alpha
    (s + j) act before H v b (sp,after) hs
  refine ⟨before,after,sp,b,act,rc,df,hs,hd,hlen,hcanon,?_⟩
  intro cm p hp
  obtain ⟨z,hz,hb⟩ := routed_query_member (atLog P (elog (s + j))) (sel (s + j)) rc.rho rc.es rc.terms
    df.tabs 0 before.acc.claims after.acc.claims [] new hc cm p hp
  exact ⟨z,hm cm z hz,built_query_parts _ _ _ _ _ hb⟩


open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Def (slotDr loopDr loopHist loopDf)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Acc (slotRhoFull)
open private ownedSlotPost from ZK60Formal.Lib.SegmentRun.JPrivacy.B1StageOps
attribute [local irreducible] slotProveFixedProg

/-- Original successful steps supply query parts at the fixed answer
positions used by the existing definition and challenge readers. -/
theorem fixed_step_queries {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (s : ℕ) (active : Bool) (cur : SlotCursor) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ)
    (out : SlotProof × SlotCursor)
    (h : ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha s active cur).res H v base).1 = some out) :
    let Ps := atLog P (elog s)
    let rhoFull := slotRhoFull Ps v base s
    ∃ df, Ps.define s (histOf beta gamma alpha cur.recs) (slotDr P v base s) = .ok df ∧
      ∀ cm p, p ∈ pushedPrivs (sel s) cm df.tabs → ∃ z ∈ out.2.acc.claims.get cm,
        z.parts = (buildClaim Ps p (claimPoint p (rhoFull.take (slotShape Ps s).1))
          (oneMinusProd (rhoFull.drop (slotShape Ps s).1))
          (maskCoef (rhoFull.drop (slotShape Ps s).1) p.extRound) Fp2.zero).parts := by
  intro Ps rhoFull
  let info : Option (Lane × Fp2 × List Fp) := match sel s with
    | none => none
    | some lane => (cur.pairs.take stage lane).map
        (fun pn => (lane, pn.1, OwnedSlot.sourcePlane prepared cur.pairs.next))
  let act := active && match sel s with | none => true | some _ => info.isSome
  let data := match info with
    | none => D s Fp2.zero
    | some (lane, pair, plane) => OwnedSlot.ownSlotData Ps (D s) lane plane pair
  let raw := (slotProveFixedProg L hL B1SliceCore.JTrTag.stage.key Ps data s act
    (histOf beta gamma alpha cur.recs) cur.acc cur.tr).res H v base
  have hp : (if act then ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha raw else none) = some out := by
    unfold ownedSlotStepProg at h
    rw [PProg.res_andThen H v _ _ (slotFixedLen Ps s) base
      (B1StageShape.slotProveFixedProg_ptLen L hL _ _ _ _ _ _ _ _)] at h
    exact h
  have hpost : ownedSlotPost Ps (sel s) stage prepared s cur beta gamma alpha raw = some out := by
    cases ha : act with
    | false => rw [ha] at hp; cases hp
    | true => rw [ha] at hp; exact hp
  obtain ⟨sp,rc,ac,r,hr,ht,hcl⟩ := SolB1DTokenClaim.post_tail Ps (sel s) stage prepared s cur beta gamma alpha raw out hpost
  obtain ⟨df,new,hd,hc⟩ := SolB1DTokenClaim.tail_claims Ps (sel s) s _ cur.acc sp rc ac raw.2 r ht
  obtain ⟨_,_,_,_,_,_,_,_,hdr,_,_,hrho,hes,_⟩ :=
    slotProveFixedProg_res_some L hL B1SliceCore.JTrTag.stage.key Ps data s act
      (histOf beta gamma alpha cur.recs) cur.acc cur.tr H v base sp rc ac hr
  refine ⟨df,?_,?_⟩
  · rw [hdr] at hd
    exact hd
  · intro cm p hp
    obtain ⟨z,hz,hb⟩ := routed_query_member Ps (sel s) rc.rho rc.es rc.terms df.tabs 0 cur.acc.claims r.2.2.1.claims [] new hc cm p hp
    refine ⟨z,?_,?_⟩
    · rw [hcl]; exact hz
    · have he := built_query_parts Ps rc.rho rc.es p z hb
      rw [hrho,hes] at he
      exact he

/-- An indexed actual step is reached at its exact answer offset and draw
history; both are the existing D2 readers, not existential replacements. -/
theorem owned_loop_fixed_visit {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) :
    ∀ n active s cur base sps last j, j < n →
      ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 = some (sps,last) →
      ∃ (before after : SlotCursor) (sp : SlotProof) (act : Bool),
        ((ownedSlotStepProg L hL P elog sel D prepared stage beta gamma alpha (s + j) act before).res H v (base + slotsFixedLen P s j)).1 = some (sp,after) ∧
        before.recs.map SlotRec.draws = cur.recs.map SlotRec.draws ++ loopDr P v base s j ∧
        ∀ cm z, z ∈ after.acc.claims.get cm → z ∈ last.acc.claims.get cm
  | 0, _, _, _, _, _, _, _, hj, _ => by omega
  | n + 1, active, s, cur, base, sps, last, j, hj, h => by
    obtain ⟨sp,next,tail,hs,ht⟩ := SolB1DMaskTerms.owned_loop_mask_cons hL P elog sel D prepared stage beta gamma alpha
      n active s cur H v base sps last h
    cases j with
    | zero =>
      refine ⟨cur,next,sp,active,?_,?_,?_⟩
      · simpa only [Nat.add_zero,show slotsFixedLen P s 0 = 0 from rfl] using hs
      · simp only [loopDr,List.range_zero,List.map_nil,List.append_nil]
      · intro cm z hz
        exact owned_loop_claims_mono hL P elog sel D prepared stage beta gamma alpha H v
          n true (s + 1) next (base + slotFixedLen P s) tail last ht cm z hz
    | succ j =>
      have hh := ZkSD2Def.ownedSlotStep_def hL P elog sel D prepared stage beta gamma alpha s active cur H v base hs
      obtain ⟨before,after,sp',act,hstep,hrecs,hmem⟩ :=
        owned_loop_fixed_visit hL P elog sel D prepared stage beta gamma alpha H v
          n true (s + 1) next (base + slotFixedLen P s) tail last j (by omega) ht
      refine ⟨before,after,sp',act,?_,?_,hmem⟩
      · simpa only [Nat.add_succ,Nat.succ_add,ZkSD2Def.slotsFixedLen_succ,Nat.add_assoc] using hstep
      · rw [hrecs,hh.2,ZkSD2Def.loopDr_succ,List.append_assoc,List.singleton_append]

/-- Exact public query parts from the existing D2 loopDf and slotRhoFull.
There is no caller-supplied equality between those readers and execution. -/
theorem original_fixed_queries {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (n : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (base : ℕ)
    (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 = some (sps,last))
    (j : ℕ) (hj : j < n) :
    let Ps := atLog P (elog (s + j))
    let df := loopDf P elog v beta gamma alpha (cur.recs.map SlotRec.draws) base s j
    let rhoFull := slotRhoFull Ps v (base + slotsFixedLen P s j) (s + j)
    ∀ cm p, p ∈ pushedPrivs (sel (s + j)) cm df.tabs → ∃ z ∈ last.acc.claims.get cm,
      z.parts = (buildClaim Ps p (claimPoint p (rhoFull.take (slotShape Ps (s + j)).1))
        (oneMinusProd (rhoFull.drop (slotShape Ps (s + j)).1))
        (maskCoef (rhoFull.drop (slotShape Ps (s + j)).1) p.extRound) Fp2.zero).parts := by
  intro Ps df rhoFull
  obtain ⟨before,after,sp,act,hs,hrecs,hmem⟩ :=
    owned_loop_fixed_visit hL P elog sel D prepared stage beta gamma alpha H v n active s cur base sps last j hj h
  obtain ⟨da,hda,hq⟩ := fixed_step_queries hL P elog sel D prepared stage beta gamma alpha (s + j) act before H v
    (base + slotsFixedLen P s j) (sp,after) hs
  have hh : histOf beta gamma alpha before.recs = loopHist P v beta gamma alpha (cur.recs.map SlotRec.draws) base s j := by
    change Hist.mk _ _ _ (before.recs.map SlotRec.draws) = _
    rw [hrecs]
    rfl
  rw [hh] at hda
  have hd : da = df := Except.ok.inj (hda.symm.trans (ZkSD2Def.loopDf_spec ⟨da,hda⟩))
  intro cm p hp
  rw [← hd] at hp
  obtain ⟨z,hz,hparts⟩ := hq cm p hp
  exact ⟨z,hmem cm z hz,hparts⟩

/-- Public ordinary query parts at every indexed slot, using the existing
answer-derived definitions and challenges at their original offsets. -/
def SlotQueryParts (P : BlockParams) (elog : ℕ → ℕ) (sel : ℕ → Option Lane) (v : ℕ → Dig)
    (beta gamma alpha : Fp2) (pre : List (List Fp2)) (base n s : ℕ) (last : SlotCursor) : Prop :=
  ∀ j, j < n →
    let Ps := atLog P (elog (s + j))
    let df := loopDf P elog v beta gamma alpha pre base s j
    let rhoFull := slotRhoFull Ps v (base + slotsFixedLen P s j) (s + j)
    ∀ cm p, p ∈ pushedPrivs (sel (s + j)) cm df.tabs → ∃ z ∈ last.acc.claims.get cm,
      z.parts = (buildClaim Ps p (claimPoint p (rhoFull.take (slotShape Ps (s + j)).1))
        (oneMinusProd (rhoFull.drop (slotShape Ps (s + j)).1))
        (maskCoef (rhoFull.drop (slotShape Ps (s + j)).1) p.extRound) Fp2.zero).parts

/-- No query-membership premise is needed at the original accepted loop. -/
theorem original_loop_queries {L : ℕ} (hL : 2 ^ 20 ≤ L) (P : BlockParams) (elog : ℕ → ℕ)
    (sel : ℕ → Option Lane) (D : (s : ℕ) → Fp2 → SlotData (atLog P (elog s)))
    (prepared : PreparedPairSource) (stage : Stage) (beta gamma alpha : Fp2)
    (H : QB L → Dig) (v : ℕ → Dig) (n : ℕ) (active : Bool) (s : ℕ) (cur : SlotCursor) (base : ℕ)
    (sps : List SlotProof) (last : SlotCursor)
    (h : ((ownedSlotsFixedProg L hL P elog sel D prepared stage beta gamma alpha n active s cur).res H v base).1 = some (sps,last)) :
    SlotQueryParts P elog sel v beta gamma alpha (cur.recs.map SlotRec.draws) base n s last := by
  intro j hj
  exact original_fixed_queries hL P elog sel D prepared stage beta gamma alpha H v n active s cur base sps last h j hj

open NativeWiring (NativeConfig NativeSample ShieldInstance)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (InStageCuts OutStageCuts InPrefixOk OutPrefixOk)
open ZK60.Lib.SegmentRun.JPrivacy.FullSaltedCoinsCountBridge (JFullSaltedCoins)
open ZK60.Lib.SegmentRun.JPrivacy.Level1View (JJointFirstRung JJointTailChain JBlkFirstRung JBlkTailChain)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (lrV2)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleRun (shieldConfigR)
open ProverTower (Committed)
open ZK60.Lib.SegmentRun.JPrivacy.ZkSD2Stg (incSlotBase outcSlotBase)

variable {rJ : JJointFirstRung} {tJ : JJointTailChain}
  {rB : Fin blocks → JBlkFirstRung} {tB : Fin blocks → JBlkTailChain}

/-- The actual input prefix supplies membership at all four original slots. -/
theorem input_prefix_queries {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : ∀ cx, StgSame (C.input.bp cx) jIncP0)
    (cs : JFullSaltedCoins rJ tJ rB tB) (smp : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : InStageCuts)
    (hp : InPrefixOk hL cs C smp active before H v base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    SlotQueryParts (C.input.bp (incCtx C.input.pub c.am.2.2.1))
      (incElog C.input.pub C.input.geo.bLogN) jIncSel v Fp2.zero Fp2.zero Fp2.zero []
      (incSlotBase (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH) base) 4 0 cur := by
  have hl := SolB1DMaskTerms.input_mask_loop hL C hStg cs smp active before H v base c hp sps cur hs
  exact original_loop_queries hL _ _ _ _ _ _ _ _ _ H v 4 _ 0 _ _ sps cur hl

/-- The actual output prefix supplies membership at all eight original slots. -/
theorem output_prefix_queries {L : ℕ} (hL : 2 ^ 20 ≤ L) (C : NativeConfig)
    (hStg : StgSame C.output.bp cCfg.output.bp)
    (cs : JFullSaltedCoins rJ tJ rB tB) (smp : NativeSample) (active : Bool)
    (before : WireRun.RunState Committed) (H : QB L → Dig) (v : ℕ → Dig) (base : ℕ) (c : OutStageCuts)
    (hp : OutPrefixOk hL cs C smp active before H v base c) (sps : List SlotProof) (cur : SlotCursor)
    (hs : c.slots.2.2.1 = some (sps,cur)) :
    SlotQueryParts C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel v
      (OutcV.bga c.am.2.2.1).1 (OutcV.bga c.am.2.2.1).2.1 (OutcV.bga c.am.2.2.1).2.2 []
      (outcSlotBase (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) (.inl .outH) base) 8 0 cur := by
  have hl := SolB1DMaskTerms.output_mask_loop hL C hStg cs smp active before H v base c hp sps cur hs
  exact original_loop_queries hL _ _ _ _ _ _ _ _ _ H v 8 _ 0 _ _ sps cur hl


open ZK60.RunShape (ClassifyRunPublicP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.RunShape.ShieldU1 (ShieldU1Run)
open ZK60.Lib.SegmentRun.JPrivacy.DeployedV2 (JDeployedConfigS)
open ZK60.Lib.SegmentRun.JPrivacy.B1RunProg (JAdmInput dInstStatic dSampleStatic verdictOf mkStartState jInBase jOutBase)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DRunCuts (headAt)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DStageCuts (cursorOf)
open ZK60.Lib.SegmentRun.JPrivacy.SolB1DGlobalParts (Ends EndsOk)

/-- Every exact global endpoint packet supplies all input/output private
query memberships from its original accepted slot executions. -/
theorem ends_query_parts {Hdr PB Θ : Type} {L : ℕ} (hL : 2 ^ 20 ≤ L)
    (R : ClassifyRunPublicP shieldS0) (hR : ShieldU1Run R) (hW : ∀ b ∈ R.blks, b.pub.Valid)
    (hIn : R.inp.Valid) (hOut : R.out.Valid) (cfg : JDeployedConfigS Hdr PB Θ R)
    (hdom : (startMsg cfg.domain).length ≤ L)
    (hsh : 48 + abLabShape.length + (cfg.hw cfg.hdr).shape.length ≤ L)
    (dBase : ShieldSample.Draws) (x : JAdmInput R) (cs : JFullSaltedCoins rJ tJ rB tB)
    (H : QB L → Dig) (v : ℕ → Dig) (e : Ends)
    (he : EndsOk hL R hR hW hIn hOut cfg hdom hsh dBase x cs H v e) :
    let P := dInstStatic cfg (verdictOf x)
    let C := shieldConfigR lrV2 P
    let smp := dSampleStatic R hR hW hIn hOut cfg dBase x cs
    let hd := headAt hL cfg hdom hsh cs smp (verdictOf x) H v
    let st := mkStartState smp hd.header hd.source
    SlotQueryParts (C.input.bp (incCtx C.input.pub e.input.am.2.2.1))
      (incElog C.input.pub C.input.geo.bLogN) jIncSel v Fp2.zero Fp2.zero Fp2.zero []
      (incSlotBase (.inl .inA) (.inl (.segM ⟨0,by decide⟩)) (.inl .inH) jInBase) 4 0
      (cursorOf st e.input.slots.2.1 e.input.slots.2.2.1 e.input.slots.2.2.2) ∧
    SlotQueryParts C.output.bp (fun _ => C.output.bp.endpointLogN) jOutcSel v
      (OutcV.bga e.output.am.2.2.1).1 (OutcV.bga e.output.am.2.2.1).2.1 (OutcV.bga e.output.am.2.2.1).2.2 []
      (outcSlotBase (.inl .outA) (.inl (.segM ⟨27,by decide⟩)) (.inl .outH) jOutBase) 8 0
      (cursorOf e.stages.block.1 e.output.slots.2.1 e.output.slots.2.2.1 e.output.slots.2.2.2) := by
  intro P C smp hd st
  obtain ⟨si,hsi⟩ := he.2.2.2.1
  obtain ⟨so,hso⟩ := he.2.2.2.2.2.2.1
  exact ⟨input_prefix_queries hL C (B1StageRunIn.shieldConfigR_inc_stgSame P)
      cs smp true st H v jInBase e.input he.2.1 si _ hsi,
    output_prefix_queries hL C (B1StageRunIn.shieldConfigR_outc_stgSame P)
      cs smp true e.stages.block.1 H v jOutBase e.output he.2.2.1 so _ hso⟩

open SolB1DTokenClaim (tokenClaimParamsNV tokenClaimPrivNV tokenClaimRecordNV tokenClaimDefNV tokenClaimRunNV)

/-- The actual native token claim tail supplies an emitted query through
the new routed-query theorem, without a claimed membership assumption. -/
theorem routed_query_nv :
    ∃ z ∈ tokenClaimRunNV.2.2.1.claims.get .inp,
      z.parts = (buildClaim tokenClaimParamsNV tokenClaimPrivNV (claimPoint tokenClaimPrivNV tokenClaimRecordNV.rho)
        (oneMinusProd tokenClaimRecordNV.es) (maskCoef tokenClaimRecordNV.es 0) Fp2.zero).parts := by
  obtain ⟨df,new,hd,hc⟩ := SolB1DTokenClaim.tail_claims tokenClaimParamsNV none 0 (histOf Fp2.zero Fp2.zero Fp2.zero []) {}
    SolB1DTokenClaim.tokenClaimProofNV tokenClaimRecordNV {} SolB1DFixedDraws.fixtureTr tokenClaimRunNV SolB1DTokenClaim.token_claim_tail_nv
  change Except.ok tokenClaimDefNV = Except.ok df at hd
  cases hd
  obtain ⟨z,hz,hb⟩ := routed_query_member tokenClaimParamsNV none tokenClaimRecordNV.rho tokenClaimRecordNV.es tokenClaimRecordNV.terms
    tokenClaimDefNV.tabs 0 {} tokenClaimRunNV.2.2.1.claims [] new hc .inp tokenClaimPrivNV (by simp [pushedPrivs,recB,tokenClaimDefNV,tokenClaimPrivNV])
  exact ⟨z,hz,built_query_parts _ _ _ _ _ hb⟩

/-- An empty-parts query is absent from the actual emitted native list. -/
theorem routed_query_refuses : ¬ ∃ z ∈ tokenClaimRunNV.2.2.1.claims.get .inp, z.parts = [] := by
  rintro ⟨z,hz,hp⟩
  have hz' : z = SolB1DTokenClaim.tokenClaimValueNV := List.mem_singleton.mp hz
  subst z
  have hl := congrArg List.length hp
  exact (by decide : (3 : ℕ) ≠ 0) hl

/-- Original native claim-tail acceptance, emitted query provenance and
an absent-query control. Component only; final production NV is separate. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := tokenEpHdrOk [SolB1DTokenClaim.tokenClaimValueNV] 1 256 = true ∧
    SolB1DTokenClaim.Generated tokenClaimRunNV.2.2.1.claims.inp
  honestAccepts _ :=
    (∃ z ∈ tokenClaimRunNV.2.2.1.claims.get .inp,
      z.parts = (buildClaim tokenClaimParamsNV tokenClaimPrivNV (claimPoint tokenClaimPrivNV tokenClaimRecordNV.rho)
        (oneMinusProd tokenClaimRecordNV.es) (maskCoef tokenClaimRecordNV.es 0) Fp2.zero).parts) ∧
    ¬ ∃ z ∈ tokenClaimRunNV.2.2.1.claims.get .inp, z.parts = []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(),⟨SolB1DTokenClaim.token_claim_header_nv,SolB1DTokenClaim.token_claim_generated_nv⟩,routed_query_nv,routed_query_refuses⟩

end ZK60.Lib.SegmentRun.JPrivacy.SolB1DQueryClaims

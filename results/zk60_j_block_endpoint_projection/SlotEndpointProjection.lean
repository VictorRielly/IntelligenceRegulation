import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBVer
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SBIb

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace SlotVerify.Endpoint

open ZK60.Exec
open ZK60.Exec.Block
open ZK60.J (Lane TermClaim Stage blocks)
open ZK60.J.Blk (JParams jSlotClaims jSlotStep jSlotsLoop jBlockSlots jHdr jBga ioLane recordOf routeCheck routeOk selected)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBVer (LaterCh jBlockVerifyG towerStepG)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SBIb (cmCountS_zero_not defineS_priv getD_io_inp getD_io_out)
open ZK60.Exec.Block.Join.W16U1 (cfgU1)
open ZK60.ProtocolClassify (progW16_shieldU1_cntInp progW16_shieldU1_cntOut)

structure EndpointGeometry where
  logWidth : Nat
  inverseRate : Nat
  rows : Nat

def tabLane : Tab → Option Lane
  | .priv p => ioLane p.cm
  | _ => none

def patchTable (inRow outRow : Nat) : Tab → Tab
  | .priv p =>
    match p.cm with
    | .inp => .priv { p with maskRow := inRow }
    | .out => .priv { p with maskRow := outRow }
    | _ => .priv p
  | t => t

def patchDef (inRow outRow : Nat) (df : SlotDef) : SlotDef :=
  { df with tabs := df.tabs.map (patchTable inRow outRow) }

def project (P : BlockParams) (geometry : EndpointGeometry) (inRow outRow : Nat) : BlockParams :=
  { P with
    endpointLogN := geometry.logWidth
    define := fun s history draws => (P.define s history draws).map (patchDef inRow outRow) }

def allEndpointsRouted (lane : Option Lane) (tabs : List Tab) : Prop :=
  ∀ tab ∈ tabs, ∀ l, tabLane tab = some l → lane = some l

private theorem any_patch (i o : Nat) (f : Tab → Bool) (preserves : ∀ x, f (patchTable i o x) = f x)
    (ts : List Tab) : (ts.map (patchTable i o)).any f = ts.any f := by
  induction ts with
  | nil => rfl
  | cons t rest ih => simp only [List.map_cons, List.any_cons, preserves, ih]

private theorem filterLength_patch (i o : Nat) (f : Tab → Bool) (preserves : ∀ x, f (patchTable i o x) = f x)
    (ts : List Tab) : ((ts.map (patchTable i o)).filter f).length = (ts.filter f).length := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons, List.filter_cons, preserves]
    split <;> simp [ih]

private theorem countPrivate_patch (i o : Nat) (ts : List Tab) :
    ((ts.map (patchTable i o)).filter Tab.isPriv).length = (ts.filter Tab.isPriv).length := by
  apply filterLength_patch
  intro t
  cases t with
  | eq | pub => rfl
  | priv p => cases hp : p.cm <;> simp [patchTable, Tab.isPriv, hp]

private theorem tabVals_patch (i o : Nat) (sel : Fp2) (rho terms : List Fp2) (ts : List Tab) :
    ∀ n, tabVals sel rho terms (ts.map (patchTable i o)) n = tabVals sel rho terms ts n := by
  induction ts with
  | nil => intro; rfl
  | cons t rest ih =>
    intro n
    have h : tabVal sel rho terms (patchTable i o t) n = tabVal sel rho terms t n := by
      cases t with
      | eq | pub => rfl
      | priv p => cases hp : p.cm <;> simp [patchTable, tabVal, hp]
    simp only [List.map_cons, tabVals, h, ih]

private theorem defChecks_patch (P : BlockParams) (geometry : EndpointGeometry) (i o s : Nat)
    (acc : Acc) (df : SlotDef) : slotDefChecks (project P geometry i o) s acc (patchDef i o df) =
      slotDefChecks P s acc df := by
  have privateShape (t : Tab) :
      (match patchTable i o t with
        | .priv p => decide ((slotShape P s).2.1 ≤ p.extRound) || decide (p.coords.length ≠ p.log)
        | _ => false) = (match t with
        | .priv p => decide ((slotShape P s).2.1 ≤ p.extRound) || decide (p.coords.length ≠ p.log)
        | _ => false) := by
    cases t with
    | eq | pub => rfl
    | priv p => cases hp : p.cm <;> simp [patchTable, hp]
  have publicShape (t : Tab) :
      (match patchTable i o t with
        | .pub v => decide (v.length ≠ 2 ^ (slotShape P s).1)
        | _ => false) = (match t with
        | .pub v => decide (v.length ≠ 2 ^ (slotShape P s).1)
        | _ => false) := by
    cases t with
    | eq | pub => rfl
    | priv p => cases hp : p.cm <;> simp [patchTable, hp]
  have hcount := countPrivate_patch i o df.tabs
  let privCheck := fun (t : Tab) => match t with
    | .priv p => decide ((slotShape P s).2.1 ≤ p.extRound) || decide (p.coords.length ≠ p.log)
    | _ => false
  let pubCheck := fun (t : Tab) => match t with
    | .pub v => decide (v.length ≠ 2 ^ (slotShape P s).1)
    | _ => false
  have hprivate := any_patch i o privCheck privateShape df.tabs
  have hpublic := any_patch i o pubCheck publicShape df.tabs
  have all : (((df.tabs.map (patchTable i o)).filter Tab.isPriv).length,
      (df.tabs.map (patchTable i o)).any privCheck, (df.tabs.map (patchTable i o)).any pubCheck) =
      ((df.tabs.filter Tab.isPriv).length, df.tabs.any privCheck, df.tabs.any pubCheck) :=
    Prod.ext hcount (Prod.ext hprivate hpublic)
  simp only [slotDefChecks, patchDef, project, slotShape, slotTerms]
  exact congrArg (fun (x : Nat × Bool × Bool) =>
    if decide (s ≠ acc.cs.length) || decide (x.1 ≠ slotTerms P s) ||
        (decide (P.kind s = SlotKind.host) == df.hosted.isEmpty) then
      .error s!"private block: slot {s} differs from the declared schedule"
    else if x.2.1 then .error s!"private block: slot {s} table shape"
    else if x.2.2 then .error s!"private block: slot {s} public table length"
    else (Except.ok () : Except String Unit))
    all

private theorem routeOk_patch (i o : Nat) (lane : Lane) (ts : List Tab) :
    routeOk lane (ts.map (patchTable i o)) = routeOk lane ts := by
  have target (t : Tab) :
      (match patchTable i o t with | .priv p => decide (ioLane p.cm = some lane) | _ => false) =
        (match t with | .priv p => decide (ioLane p.cm = some lane) | _ => false) := by
    cases t with
    | eq | pub => rfl
    | priv p => cases hp : p.cm <;> simp [patchTable, hp]
  have other (t : Tab) :
      (match patchTable i o t with
        | .priv p => match ioLane p.cm with | some l => decide (l ≠ lane) | none => false
        | _ => false) = (match t with
        | .priv p => match ioLane p.cm with | some l => decide (l ≠ lane) | none => false
        | _ => false) := by
    cases t with
    | eq | pub => rfl
    | priv p => cases hp : p.cm <;> simp [patchTable, hp]
  unfold routeOk
  rw [filterLength_patch i o _ target, any_patch i o _ other]

private theorem routeCheck_project (H : HIn → Dig) (P : BlockParams) (g : EndpointGeometry)
    (i o k s : Nat) (hist : Hist) (t : Tr) :
    routeCheck H (project P g i o) k s hist t = routeCheck H P k s hist t := by
  unfold routeCheck
  cases h : selected k s with
  | none => rfl
  | some lane =>
    cases hd : P.define s hist (t.challengeFp2Vec H (P.draws s)).1 with
    | error reason => simp [project, hd, Except.map]
    | ok df => simp [project, hd, Except.map, patchDef, routeOk_patch]

theorem routed_claims_project (P : BlockParams) (g : EndpointGeometry) (i o : Nat)
    (lane : Option Lane) (rho es terms : List Fp2) (tabs : List Tab) (n : Nat)
    (claims : Claims4) (records : List (Lane × TermClaim)) (routing : allEndpointsRouted lane tabs) :
    jSlotClaims (project P g i o) lane rho es terms (tabs.map (patchTable i o)) n claims records =
      jSlotClaims P lane rho es terms tabs n claims records := by
  induction tabs generalizing n claims records with
  | nil => rfl
  | cons tab rest ih =>
    have hrest : allEndpointsRouted lane rest := fun p hp l hl => routing p (List.mem_cons_of_mem _ hp) l hl
    cases tab with
    | eq point start => exact ih n claims records hrest
    | pub values => exact ih n claims records hrest
    | priv table =>
      cases cmEq : table.cm with
      | a | h =>
        have same (point : List Fp2) (cd cm value : Fp2) :
            buildClaim (project P g i o) table point cd cm value = buildClaim P table point cd cm value := by
          simp [buildClaim, rowLog, project, cmEq]
        cases lane <;> simp [patchTable, jSlotClaims, ioLane, cmEq, same, ih, hrest]
      | inp | out =>
        have existsLane : ∃ l, tabLane (.priv table) = some l := by
          simp [tabLane, ioLane, cmEq]
        obtain ⟨l, hl⟩ := existsLane
        have selectedLane := routing (.priv table) List.mem_cons_self l hl
        subst lane
        have holds := hl
        change ioLane table.cm = some l at holds
        have this : (match table.cm with | Cm.inp => Lane.input | _ => Lane.output) = l := by
          cases hl' : table.cm <;> simp [hl', ioLane] at holds ⊢ <;> exact holds
        subst l
        simp only [List.map_cons, patchTable, cmEq, jSlotClaims, ioLane, ↓reduceIte]
        simp only [recordOf, claimPoint]
        simp only [cmEq] at ih hrest
        split <;> first | exact ih _ _ _ hrest | rfl

private def eraseClaims (v : SlotRec × Acc × Tr) : SlotRec × Acc × Tr :=
  (v.1, { v.2.1 with claims := {} }, v.2.2)

private def slotBody (H : HIn → Dig) (s : Nat) (label : String) (sp : SlotProof) (acc : Acc)
    (draws : List Fp2 × Tr) (shape : Nat × Nat × Nat) (check : Except String Unit)
    (termCount : Nat) (hosted : List (Nat × Fp2))
    (values : Fp2 → List Fp2 → Except String (List Fp2)) (poly : List Fp2 → Fp2)
    (post : Fp2 → Fp2 → List Fp2 → Acc) : Except String (SlotRec × Acc × Tr) :=
  check.bind fun _ =>
  let ct := (draws.2.absorbU64 H labPbSlot (UInt64.ofNat s)).challengeFp2 H
  (exGuard ct.1.isZero "zero CFS mask challenge; discard attempt").bind fun _ =>
  (exGuard (decide (sp.terms.length ≠ termCount)) s!"private block: slot {s} terminal count").bind fun _ =>
  (hostedSum acc.scalars sp.scalar hosted).bind fun claimed =>
  let sv := scVerify H claimed shape.2.2 (shape.1 + shape.2.1) sp.rounds
    (ct.2.absorbFp2 H labPbScalar [sp.scalar])
  (scCheck s label sv.1).bind fun fr =>
  let rho := fr.2.take shape.1
  let es := fr.2.drop shape.1
  (values (oneMinusProd es) rho).bind fun vs =>
  (exGuard (es.any (fun x => x.isZero || decide (x = Fp2.one)))
    "degenerate terminal mask challenge; discard attempt").bind fun _ =>
  let g := (fr.1.sub (poly vs)).mul ct.1.inv
  .ok (⟨draws.1, ct.1, sp.scalar, claimed, rho, es, sp.terms, fr.1⟩,
    post ct.1 g fr.2, sv.2.absorbFp2 H labPbTerm sp.terms)

private theorem map_bind {ε α β γ : Type} (value : Except ε α) (next : α → Except ε β) (f : β → γ) :
    (value.bind next).map f = value.bind (fun x => (next x).map f) := by
  cases value <;> rfl

private theorem map_ok {ε β γ : Type} (value : β) (f : β → γ) :
    (Except.ok (ε := ε) value).map f = .ok (f value) := rfl

private theorem slotBody_erased (H : HIn → Dig) (s : Nat) (label : String) (sp : SlotProof) (acc : Acc)
    (draws : List Fp2 × Tr) (shape : Nat × Nat × Nat) (check : Except String Unit)
    (termCount : Nat) (hosted : List (Nat × Fp2))
    (values : Fp2 → List Fp2 → Except String (List Fp2)) (poly : List Fp2 → Fp2)
    (post : Fp2 → Fp2 → List Fp2 → Acc) :
    (slotBody H s label sp acc draws shape check termCount hosted values poly post).map eraseClaims =
      slotBody H s label sp acc draws shape check termCount hosted values poly
        (fun c g rho => { post c g rho with claims := {} }) := by
  simp only [slotBody, map_bind, map_ok, eraseClaims]

private theorem bind_ok {ε α β : Type} (value : α) (next : α → Except ε β) :
    (Except.ok (ε := ε) value).bind next = next value := rfl

set_option maxHeartbeats 18000 in
private theorem slotStep_body (H : HIn → Dig) (P : BlockParams) (s : Nat) (hist : Hist)
    (sp : SlotProof) (acc : Acc) (start : Tr) (df : SlotDef)
    (defined : P.define s hist (start.challengeFp2Vec H (P.draws s)).1 = .ok df) :
    slotStep H P s hist sp acc start =
      slotBody H s (P.name s) sp acc (start.challengeFp2Vec H (P.draws s)) (slotShape P s)
        (slotDefChecks P s acc df) (df.tabs.filter Tab.isPriv).length df.hosted
        (fun sel rho => tabVals sel rho sp.terms df.tabs 0) df.poly
        (fun c g rho => slotAcc P s acc df c sp.scalar g rho sp.terms) := by
  simp only [slotStep, defined, bind, bind_ok, slotBody, pure, Except.pure]

private theorem erase_step (H : HIn → Dig) (P : BlockParams) (g : EndpointGeometry) (i o s : Nat)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (start : Tr) :
    (slotStep H (project P g i o) s hist sp acc start).map eraseClaims =
      (slotStep H P s hist sp acc start).map eraseClaims := by
  cases hdf : P.define s hist (start.challengeFp2Vec H (P.draws s)).1 with
  | error reason =>
    simp [slotStep, project, hdf, Except.map, bind, Except.bind]
  | ok df =>
    have newDef : (project P g i o).define s hist
        (start.challengeFp2Vec H ((project P g i o).draws s)).1 = .ok (patchDef i o df) := by
      simp [project, hdf, Except.map]
    rw [slotStep_body H _ s hist sp acc start _ newDef, slotStep_body H _ s hist sp acc start _ hdf,
      slotBody_erased, slotBody_erased, defChecks_patch]
    simp only [project, patchDef, countPrivate_patch, tabVals_patch]
    rfl

theorem slot_project (H : HIn → Dig) (P : BlockParams) (g : EndpointGeometry) (i o k s : Nat)
    (hist : Hist) (sp : SlotProof) (acc : Acc) (start : Tr)
    (routing : ∀ df, P.define s hist (start.challengeFp2Vec H (P.draws s)).1 = .ok df →
      allEndpointsRouted (selected k s) df.tabs) :
    jSlotStep H (project P g i o) k s hist sp acc start = jSlotStep H P k s hist sp acc start := by
  have same := erase_step H P g i o s hist sp acc start
  unfold jSlotStep
  rw [routeCheck_project]
  apply congrArg (fun f => routeCheck H P k s hist start >>= f)
  funext _
  cases p₀ : slotStep H (project P g i o) s hist sp acc start with
  | error e =>
    cases p₁ : slotStep H P s hist sp acc start with
    | error e' =>
      have he : e = e' := by simpa [p₀, p₁, Except.map] using same
      rw [he]
      rfl
    | ok v => simp [p₀, p₁, Except.map] at same
  | ok v =>
    cases p₁ : slotStep H P s hist sp acc start with
    | error e => simp [p₀, p₁, Except.map] at same
    | ok w =>
      obtain ⟨r, a, t⟩ := v
      obtain ⟨r', a', t'⟩ := w
      simp only [p₀, p₁, Except.map, eraseClaims, Except.ok.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, sameAcc, rfl⟩ := same
      have sameAfter (cl : Claims4) : { a with claims := cl } = { a' with claims := cl } :=
        congrArg (fun after : Acc => { after with claims := cl }) sameAcc
      obtain ⟨df, hdf, _, _, _, hdraws, _, _, _⟩ := slotStep_ok H P s hist sp acc start r a' t p₁
      have dr : P.define s hist r.draws = .ok df := by rw [hdraws]; exact hdf
      have projected : (project P g i o).define s hist r.draws = .ok (patchDef i o df) := by
        simp [project, dr, Except.map]
      have sameClaims := routed_claims_project P g i o (selected k s) r.rho r.es r.terms df.tabs
        0 acc.claims [] (routing df hdf)
      simp only [bind, Except.bind, dr, projected, patchDef, sameClaims]
      cases jSlotClaims P (selected k s) r.rho r.es r.terms df.tabs 0 acc.claims [] with
      | error e => rfl
      | ok result =>
        obtain ⟨cl, records⟩ := result
        simp only [pure, Except.pure, sameAfter]

def routesEveryDefinition (P : BlockParams) (k : Nat) : Prop :=
  ∀ s hist draws df, P.define s hist draws = .ok df → allEndpointsRouted (selected k s) df.tabs

theorem loop_project (H : HIn → Dig) (P : BlockParams) (g : EndpointGeometry) (i o k : Nat)
    (routing : routesEveryDefinition P k) (b gamma a : Fp2) (rs : List SlotRec) (s : Nat)
    (proofs : List SlotProof) (acc : Acc) (ios : List (Lane × TermClaim)) (t : Tr) :
    jSlotsLoop H (project P g i o) k b gamma a rs s proofs acc ios t =
      jSlotsLoop H P k b gamma a rs s proofs acc ios t := by
  induction proofs generalizing s rs acc ios t with
  | nil => rfl
  | cons proof rest ih =>
    simp only [jSlotsLoop]
    rw [slot_project H P g i o k s (histOf b gamma a rs) proof acc t
      (fun df h => routing s _ _ df h)]
    split
    · rfl
    · exact ih _ _ _ _ _

def projectJ {SrcC FP : Type} (J : JParams SrcC FP) (g : EndpointGeometry) (i o : Nat) : JParams SrcC FP :=
  { J with P := project J.P g i o }

theorem blockSlots_project {SrcC FP : Type} (H : HIn → Dig) (J : JParams SrcC FP)
    (g : EndpointGeometry) (i o k : Nat) (core : Core) (t : Tr) (routing : routesEveryDefinition J.P k) :
    jBlockSlots H (projectJ J g i o) k core t = jBlockSlots H J k core t := by
  have h₁ : jBga H (projectJ J g i o) core t = jBga H J core t := rfl
  have h₂ : jHdr H (projectJ J g i o) core t = jHdr H J core t := rfl
  have hP : (projectJ J g i o).P = project J.P g i o := rfl
  simp only [jBlockSlots, h₁, h₂, hP, loop_project H J.P g i o k routing]

/-- After profile admission, projecting endpoint log, rate, row count, and the two
mask rows leaves the installed joint block's result and output transcript identical. -/
theorem jBlockVerifyG_project {SrcC FP : Type} (H : HIn → Dig) (lc : LaterCh) (J : JParams SrcC FP)
    (g : EndpointGeometry) (i o k : Nat) (core : Core) (bytes : Option (List UInt8)) (t : Tr)
    (routing : routesEveryDefinition J.P k) :
    jBlockVerifyG H lc (projectJ J g i o) k core bytes t = jBlockVerifyG H lc J k core bytes t := by
  have blocks := blockSlots_project H J g i o k core t routing
  unfold jBlockVerifyG
  rw [blocks]
  rfl

theorem routed_program (P : BlockParams) (k : Fin blocks) (cnA cnM ioIn ioOut : Nat) (pubs : PubTabs)
    (source : P.define = defineS (DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut) pubs) :
    routesEveryDefinition P k.val := by
  intro s hist draws df hdf tab htab lane hLane
  rw [source] at hdf
  cases tab with
  | eq | pub => cases hLane
  | priv p =>
    obtain ⟨sym, mem, rfl⟩ := defineS_priv hdf p htab
    change ioLane sym.cm = some lane at hLane
    let program := DefW16.progW16 (cfgU1 cnA cnM) ioIn ioOut
    cases cmEq : sym.cm with
    | a | h => simp [cmEq, ioLane] at hLane
    | inp =>
      have hs : s = 21 := by
        by_contra h
        have count := getD_map_dflt (fun sl : SlotS => cmCountS .inp sl.tabs) SlotS.empty program s
        dsimp only [program] at count
        rw [progW16_shieldU1_cntInp] at count
        change (List.replicate 21 0 ++ [1, 0]).getD s 0 = _ at count
        rw [getD_io_inp s h] at count
        exact cmCountS_zero_not .inp _ count.symm sym mem cmEq
      rw [cmEq, ioLane] at hLane
      obtain rfl := (Option.some.inj hLane).symm
      subst s
      simp [selected, ZK60.J.Blk.scIoIn, Stage.site, k.isLt]
    | out =>
      have hs : s = 22 := by
        by_contra h
        have count := getD_map_dflt (fun sl : SlotS => cmCountS .out sl.tabs) SlotS.empty program s
        dsimp only [program] at count
        rw [progW16_shieldU1_cntOut] at count
        change (List.replicate 22 0 ++ [1]).getD s 0 = _ at count
        rw [getD_io_out s h] at count
        exact cmCountS_zero_not .out _ count.symm sym mem cmEq
      rw [cmEq, ioLane] at hLane
      obtain rfl := (Option.some.inj hLane).symm
      subst s
      simp [selected, ZK60.J.Blk.scIoIn, ZK60.J.Blk.scIoOut, Stage.site, k.isLt]

theorem installed_endpoint_geometry {SrcC FP : Type} (H : HIn → Dig) (lc : LaterCh) (J : JParams SrcC FP)
    (g : EndpointGeometry) (i o : Nat) (k : Fin blocks) (core : Core) (bytes : Option (List UInt8)) (t : Tr)
    (tag : MTag) (ioIn ioOut : Nat) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (installed : J.P = ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k.val) :
    jBlockVerifyG H lc (projectJ J g i o) k.val core bytes t =
      jBlockVerifyG H lc J k.val core bytes t := by
  apply jBlockVerifyG_project
  obtain ⟨ly, pb, eq⟩ := ZK60.J.Run.jPk_cov tag ioIn ioOut checkOpening Rp k.val
  have certified := installed.trans eq
  apply routed_program J.P k ly.cnA ly.cnM ioIn ioOut
  rw [certified]
  rfl

/-- With the default mask-row placement, the profile row count determines the
two rows as in the native layout. The joint block is independent of the profile. -/
theorem installed_endpoint_profile {SrcC FP : Type} (H : HIn → Dig) (lc : LaterCh) (J : JParams SrcC FP)
    (old new : EndpointGeometry) (k : Fin blocks) (core : Core) (bytes : Option (List UInt8)) (t : Tr)
    (tag : MTag) (ioIn ioOut : Nat) (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0)
    (installed : J.P = ZK60.J.Run.jPk tag ioIn ioOut checkOpening Rp k.val) :
    jBlockVerifyG H lc (projectJ J old (old.rows - 5) (old.rows - 5)) k.val core bytes t =
      jBlockVerifyG H lc (projectJ J new (new.rows - 5) (new.rows - 5)) k.val core bytes t :=
  (installed_endpoint_geometry H lc J old (old.rows - 5) (old.rows - 5)
    k core bytes t tag ioIn ioOut checkOpening Rp installed).trans
    (installed_endpoint_geometry H lc J new (new.rows - 5) (new.rows - 5)
      k core bytes t tag ioIn ioOut checkOpening Rp installed).symm

end SlotVerify.Endpoint

#print axioms SlotVerify.Endpoint.routed_program
#print axioms SlotVerify.Endpoint.installed_endpoint_geometry
#print axioms SlotVerify.Endpoint.installed_endpoint_profile

import SlotConstDefineModel
import SlotRoutedInstalled
import ZK60Formal.Lib.SegmentRun.JPrivacy.LeafRuleExec

set_option autoImplicit false
set_option Elab.async false

namespace SlotVerify.TableBuilder

open ZK60.Exec ZK60.Exec.Block DefW16
open SlotVerify.Endpoint (patchTable patchDef project)
open SlotVerify.Routed (compactEndpoint)

private def setEndpointRows (inRow outRow : Nat) : TabS → TabS
  | .priv p =>
    match p.cm with
    | .inp => .priv { p with maskRow := inRow }
    | .out => .priv { p with maskRow := outRow }
    | _ => .priv p
  | table => table

private def setSlotRows (inRow outRow : Nat) (slot : SlotS) : SlotS :=
  { slot with tabs := slot.tabs.map (setEndpointRows inRow outRow) }

private theorem setRows_eval (inRow outRow : Nat) (ev : Sym → Fp2) (publicValues : Nat → List Fp2)
    (table : TabS) :
    (setEndpointRows inRow outRow table).eval ev publicValues =
      patchTable inRow outRow (table.eval ev publicValues) := by
  cases table with
  | eq | pub => rfl
  | priv p =>
    cases hc : p.cm <;>
      simp [setEndpointRows, TabS.eval, PrivS.eval, patchTable, hc]

private theorem numTabs_rows (aBase hBase previousIn previousOut inRow outRow : Nat)
    (tables : List TabS) (aSite hSite publicSite : Nat) :
    (numTabs aBase hBase previousIn previousOut aSite hSite publicSite tables).map
        (setEndpointRows inRow outRow) =
      numTabs aBase hBase inRow outRow aSite hSite publicSite tables := by
  induction tables generalizing aSite hSite publicSite with
  | nil => rfl
  | cons first rest ih =>
    cases first with
    | eq | pub => simp [numTabs, setEndpointRows, ih]
    | priv p =>
      cases hc : p.cm <;>
        simp [numTabs, setRow, setEndpointRows, hc, ih]

private theorem numProg_rows (aBase hBase previousIn previousOut inRow outRow : Nat)
    (slots : List SlotS) (aSite hSite : Nat) :
    (numProg aBase hBase previousIn previousOut aSite hSite slots).map (setSlotRows inRow outRow) =
      numProg aBase hBase inRow outRow aSite hSite slots := by
  induction slots generalizing aSite hSite with
  | nil => rfl
  | cons first rest ih =>
    simp [numProg, numSlot, setSlotRows, numTabs_rows, ih]

theorem defineS_patch_rows (cfg : W16Cfg) (previousIn previousOut inRow outRow : Nat)
    (publicValues : PubTabs) (slot : Nat) (hist : Hist) (draws : List Fp2) :
    (defineS (progW16 cfg previousIn previousOut) publicValues slot hist draws).map
        (patchDef inRow outRow) =
      defineS (progW16 cfg inRow outRow) publicValues slot hist draws := by
  have program : (progW16 cfg previousIn previousOut).map (setSlotRows inRow outRow) =
      progW16 cfg inRow outRow := by
    unfold progW16
    exact numProg_rows _ _ _ _ _ _ _ _ _
  have selected (slots : List SlotS) (k : Nat) :
      (slots.map (setSlotRows inRow outRow)).getD k SlotS.empty =
        setSlotRows inRow outRow (slots.getD k SlotS.empty) := by
    induction slots generalizing k with
    | nil => cases k <;> rfl
    | cons head rest ih => cases k <;> simp_all
  rw [defineS, defineS, ← program, selected]
  by_cases canonical : HistCanon hist draws
  · simp only [canonical, ite_true, setSlotRows]
    by_cases hasZero : (((progW16 cfg previousIn previousOut).getD slot SlotS.empty).nonzero.any
        (fun expression => (expression.eval hist slot draws).isZero)) = true
    · simp only [hasZero, ite_true, Except.map]
    · simp only [hasZero, Bool.false_eq_true, ite_false, Except.map, patchDef, List.map_map, Function.comp_def, setRows_eval]
  · simp only [canonical, ite_false, Except.map]

open ZK60.RunShape (ClassifyRunPublicP RunBlock)
open ZK60.RunShape.Shield (ShieldLayer shieldCal shieldS0 shieldShape)
open ZK60.RunShape.ShieldU1 (shieldExportU1)
open ZK60.Lib.SegmentRun.JPrivacy.LeafRuleExec (LeafRule jPkR shdU1_Pk0R covParamsW16R)
open ZK60.Exec.Block.Join.W16U1.Tab (pubsU1)
open ZK60.ProtocolClassify (shdP_bitLay shdP_w16Pub)

theorem projected_jPkR_define (rule : LeafRule) (tag : MTag) (previousIn previousOut inRow outRow : Nat)
    (checkOpening : (HIn → Dig) → Cm → List Block.ZClaim → Tr → Except String Unit)
    (publicRun : ClassifyRunPublicP shieldS0) (block : Nat) (layer : ShieldLayer)
    (blockPublic : RunBlock shieldS0)
    (layerAt : shieldExportU1[min block 25]? = some layer)
    (blockAt : publicRun.blks[min block 25]? = some blockPublic)
    (cal : blockPublic.cal = shieldCal layer) :
    let publicBlock := cast (congrArg (fun c => ZK60.Block.BlockPublic (c.over shieldS0)) cal) blockPublic.pub
    (project (jPkR rule tag previousIn previousOut checkOpening publicRun block) compactEndpoint inRow outRow).define =
      defineS (stageProgram ⟨⟨layer.cnA, layer.cnM⟩, inRow, outRow⟩)
        (pubsU1 publicBlock (shdP_bitLay layer) (shdP_w16Pub layer publicBlock) (shieldShape layer).nG) := by
  classical
  simp only [jPkR, shdU1_Pk0R, layerAt, blockAt, dite_eq_left cal]
  funext slot hist draws
  exact defineS_patch_rows _ previousIn previousOut inRow outRow _ slot hist draws

end SlotVerify.TableBuilder

#print axioms SlotVerify.TableBuilder.defineS_patch_rows

#print axioms SlotVerify.TableBuilder.projected_jPkR_define

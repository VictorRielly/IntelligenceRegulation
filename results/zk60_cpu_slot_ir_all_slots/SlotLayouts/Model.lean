import ZK60Formal.BlockW16U1HostTzc
import ZK60Formal.SlotW16BuildCheck

set_option autoImplicit false

namespace SlotLayouts

open ZK60.Exec ZK60.Exec.Slot ZK60.Exec.Block
open ZK60.Exec.Slot.W16R2 (Seg ShapeW scRS)

def fp2 (re im : Nat) : Fp2 := ⟨⟨UInt64.ofNat re⟩, ⟨UInt64.ofNat im⟩⟩

deriving instance DecidableEq, Repr for SubTerm, Body, Term, Ir

inductive Position where
  | rho (i : Nat)
  | flip (i : Nat)
  | fixed (word : Fp2)
  deriving DecidableEq, Repr

inductive Table where
  | eq (start : Nat) (draws : List Fp2)
  | pub
  | priv (cm : Nat) (slices : List (Nat × Fp2)) (log : Nat) (coords : List Position) (mask extension : Nat)
  deriving DecidableEq, Repr

inductive Origin where
  | one
  | negOne
  | constant
  | slotDraw (kind : Seg) (offset : Nat)
  | zeta (power : Nat)
  | named (label : String)
  deriving Repr

structure Coefficient where
  value : Fp2
  origin : Origin

structure CapturedSlot where
  draws : List Fp2
  nonzero : List Nat
  tables : List Table
  tableNames : List String
  tableOrigins : List String
  hosted : List (Nat × Fp2)
  ir : Ir Coefficient

structure Capture where
  layer : Nat
  groups : Nat
  cnA : Nat
  cnM : Nat
  shAo : Nat
  shS : Nat
  shH : Nat
  shZ : Nat
  gate : Nat
  ioIn : Nat
  ioOut : Nat
  beta : Fp2
  gamma : Fp2
  alpha : Fp2
  slots : List CapturedSlot

def cmIndex : Cm → Nat
  | .a => 0
  | .h => 1
  | .inp => 2
  | .out => 3

def toPosition : Coord → Position
  | .rho i => .rho i
  | .flip i => .flip i
  | .fixed value => .fixed value

def toTable : Tab → Table
  | .eq point start => .eq start point
  | .pub _ => .pub
  | .priv p => .priv (cmIndex p.cm) p.slices p.log (p.coords.map toPosition) p.maskRow p.extRound

def Capture.history (c : Capture) : Hist := ⟨c.beta, c.gamma, c.alpha, c.slots.map CapturedSlot.draws⟩

def modelSlot (c : Capture) (s : Nat) : SlotS :=
  (DefW16.progW16 (Join.W16U1.cfgU1 c.cnA c.cnM) c.ioIn c.ioOut).getD s SlotS.empty

private def Capture.expectedTableNames (c : Capture) (slot : Nat) : List String :=
  let cfg := Join.W16U1.cfgU1 c.cnA c.cnM
  let planes := ZK60.Exec.Slot.Build.Lay.aPlanes cfg.p cfg.fams
  let tag := fun t : Nat => c.gamma.mulBase (Fp.new (UInt64.ofNat t))
  let segs := fun s => ZK60.Exec.Slot.W16R2.splitDraws (ZK60.Exec.Slot.W16R2.draws cfg.sh s)
    ((c.slots[s]?).map CapturedSlot.draws |>.getD [])
  let ctx : ZK60.Exec.L13.Ctx := ⟨cfg.sh, cfg.p, planes, cfg.fams, cfg.logCols, [],
    c.alpha, c.beta, tag (ZK60.Circuit.tagW 8), tag ZK60.Circuit.tagExp, tag ZK60.Circuit.tagAct, segs⟩
  (ZK60.Exec.L13.build ctx slot).1

private def segmentStart (tag : Seg) (j : Nat) : List (Seg × Nat) → Option (Nat × Nat)
  | [] => none
  | (kind, length) :: rest =>
    if tag = kind then some (j, length) else segmentStart tag (j + length) rest

private def matchesDraw (sh : ShapeW) (slot : Nat) (kind : Seg) (j : Nat) : Sym → Bool
  | .dr actualSlot number =>
    match segmentStart kind 0 (ZK60.Exec.Slot.W16R2.draws sh slot) with
    | some (start, length) => actualSlot == slot && j < length && number == start + j
    | none => false
  | _ => false

private def constant : Sym → Bool
  | .one | .negOne | .zero | .base _ | .p16 _ | .p256 _ | .u64 _ => true
  | _ => false

private def checkNamed (sh : ShapeW) (slot : Nat) (name : String) (sym : Sym) : Bool :=
  match name, sym with
  | "lam_z", e => matchesDraw sh scRS .lam 0 e
  | "this_slot's_pad_weight_(it_draws_no_mu)", e => matchesDraw sh slot .muPad 0 e
  | "alpha", .alpha => true
  | "-beta", .neg .beta => true
  | "-beta^2", .neg (.mul .beta .beta) => true
  | "alpha_-_g_exp", .sub .alpha (.gtag 129) => true
  | "alpha_-_2048_-_g_act", .sub (.sub .alpha (.base 2048)) (.gtag 134) => true
  | "alpha_-_(lookup_cst_+_g_u8)", .sub .alpha (.add (.base _) (.gtag _)) => true
  | _, _ => false

private def checkOrigin (sh : ShapeW) (slot : Nat) (coef : Coefficient) (sym : Sym) : Bool :=
  match coef.origin, sym with
  | .slotDraw kind j, s => matchesDraw sh slot kind j s
  | .zeta power, .pow base exp => power == exp && matchesDraw sh slot .zeta 0 base
  | .one, s => constant s && coef.value == Fp2.one
  | .negOne, s => constant s && coef.value == Fp2.one.neg
  | .constant, s => constant s
  | .named name, s => checkNamed sh slot name s
  | _, _ => false

private def coefficients {α : Type} (ir : Ir α) : List α :=
  (ir.nodes.flatMap fun node => match node with
    | .affine k terms => k :: terms.map Prod.fst
    | .sum subs => subs.map SubTerm.coef) ++ ir.terms.map Term.coef

private def badOrigin (sh : ShapeW) (s : Nat) (model : Ir Sym) (got : Ir Coefficient) : Option String := do
  let pairs := (coefficients got).zip (coefficients model)
  let (coef, _) ← pairs.find? fun (coef, sym) => !checkOrigin sh s coef sym
  some s!"coefficient provenance {repr coef.origin} does not match its model symbol"

private def expectedOrigin : TabS → String → Bool
  | .eq _ _, origin => origin == "eq-of-challenges"
  | .pub _, origin => origin == "public-from-shape" || origin.startsWith "public-with-challenge:"
  | .priv p, origin =>
    let fixed := p.coords.countP fun c => match c with | .fixed _ => true | _ => false
    let extension := p.slices.any Prod.snd
    origin == s!"committed(fixed={fixed},ext-slice-coef={extension})"

private def mismatch {α : Type} [DecidableEq α] [Repr α] (label : String)
    (captured expected : List α) : Option String := do
  let idx ← (List.range (max captured.length expected.length)).find? fun i => captured[i]? != expected[i]?
  some s!"{label}[{idx}] native {repr captured[idx]?}; Lean {repr expected[idx]?}"

/-- The captured counter offsets identify the precise `define` draws checked by `nonzero`. -/
def nonzeroDiff (s : Nat) (observed : CapturedSlot) (expected : SlotS) : Option String :=
  let model := expected.nonzero.map fun
    | .dr slot i => if slot = s ∧ i < observed.draws.length then some i else none
    | _ => none
  mismatch "nonzero draw" (observed.nonzero.map some) model

def Capture.diffAt (c : Capture) (s : Nat) : Option String := do
  match c.slots[s]? with
  | none => some "missing captured slot"
  | some got =>
    let expected := modelSlot c s
    let eval := Sym.eval c.history s got.draws
    let modelTables := expected.tabs.map (fun t => toTable (t.eval eval fun _ => []))
    let modelNodes := (expected.ir.map eval).nodes
    let modelTerms := (expected.ir.map eval).terms
    let built := got.ir.map Coefficient.value
    let sh := (Join.W16U1.cfgU1 c.cnA c.cnM).sh
    if got.draws.length != ZK60.Exec.Slot.W16R2.drawLen sh s then some "draw count"
    else
      (nonzeroDiff s got expected).orElse fun _ =>
      (mismatch "table" got.tables modelTables).orElse fun _ =>
        (mismatch "node" built.nodes modelNodes).orElse fun _ =>
        (mismatch "term" built.terms modelTerms).orElse fun _ =>
        (mismatch "hosted coefficient" got.hosted
          (expected.hosted.map (fun (h, coef) => (h, eval coef)))).orElse fun _ =>
        (mismatch "IR table descriptor" got.tableNames (c.expectedTableNames s)).orElse fun _ =>
        if !((expected.tabs.zip got.tableOrigins).all fun (tab, origin) => expectedOrigin tab origin) then
          some "table provenance"
        else badOrigin sh s expected.ir got.ir

def Capture.layerMatches (c : Capture) : Bool :=
  match ZK60.RunShape.ShieldU1.shieldExportU1[c.layer]? with
  | none => false
  | some l => decide (l = ⟨c.shAo, c.shS, c.shH, c.shZ, c.gate, c.cnA, c.cnM, c.groups⟩)

end SlotLayouts

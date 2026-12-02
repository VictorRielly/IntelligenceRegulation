/-
D63 lane J5: the agreement check of the B6b tower's executable verifier for the later rungs (`B6bTowerExec.lean`)
against the Rust code.

Run (through the zk60 resource guard):
  lake -d formal env lean --run formal/ZK60Formal/J5CorpusCheck.lean <corpus> [--mutant]

The corpus is written by the TEST-ONLY Rust module `wide/row_fold/native/tower/j5_tower_export.rs` (test
`j5_tower_corpus_export`, `#[ignore]`, output `$J5_CORPUS_OUT`). For each PROOF it gives the verifier-owned shapes,
the bind inputs, the Rust bind's clone state (`TRIAL`) and child (`CTX`: the block's native-tower-plan digest;
`CHILD`: J's child transcript), the first rung's bytes and its output (the W2 `SwitchBatch` and root, `B2`/`B2W`); for
each CASE the outer transcript, an input modifier, the wire bytes and the Rust verdict (`DEC`: the decoder refused;
`VER`: `verify_attached` refused; `OK` with the new outer state and counter).

This file runs the SAME definitions the theorems are about: `decodeTower`/`decodeJoint` for the stage, then
`towerVerify`/`jointVerify` with BLAKE3 and the derived keys, and the ABSTRACT FIRST RUNG instantiated by the corpus:
its decoder accepts exactly the Rust's first-rung bytes (block; J's first rung is a `LaterWire` decoded here), and its
replay returns the Rust's W2 batch exactly when it is given the Rust's child (the block's context digest; J's child
transcript), the roots (and, for J, the decoded first rung), and refuses otherwise. A case passes
when the stage AND (on acceptance) the new outer state and counter agree. For each honest case it also compares the
Lean bind's clone and child with the Rust's.

`--first` (D98 milestone 2) replaces J's abstract first rung by the EXECUTABLE one (`firstJoint`,
`B6bFirstExec.lean`) on J's small proofs (`smallSrc`; the installed `JI` keeps the stand-in, its direct generator
weights being too large for this interpreter), so every J case runs `jointVerify` with nothing abstract; it also
checks, per honest J proof, that `firstJoint` on the Lean bind's child and draws returns exactly the Rust's W2 batch
(`firstAgrees`). `--first-mutant` is its negative control: `firstJoint` without the source columns' authentication;
it must disagree with the Rust on the `src_*` path, salt and word cases.

`--mutant` is the Lean-side negative control: BASE without the authentication of the independent mask column; it must
disagree with the Rust on the `base_mask_path_flip` cases. It prints `N checks, F failed` and exits nonzero on any
failure. Not imported by the library root (it defines `main`).
-/
import ZK60Formal.B6bTowerExec
import ZK60Formal.B6bFirstExec

namespace ZK60.B6b.TowerExec.CorpusCheck

open ZK60.Exec ZK60.B6b.TowerExec

/-! ## Keys -/

def ctxTranscript : String := "hashline-zk-mr1 2026-09-20 fiat-shamir transcript"
def ctxColumn : String := "hashline-zk-mr1 2026-09-20 pcs column digest"
def ctxLeaf : String := "hashline-zk-mr1 2026-09-20 pcs salted merkle leaf"
def ctxNode : String := "hashline-zk-mr1 2026-09-20 pcs merkle inner node"

/-- `OPENING_PROFILE` (`native.rs:31`). -/
def openingProfile : String := "hashline-zk-mr1/b6b-wide-opening-dev-only/1"

def ba (l : List UInt8) : ByteArray := ⟨l.toArray⟩

/-- `blake3::derive_key(context, profile)`. -/
def derive (ctx prof : String) : Dig := toDig (Blake3.deriveKey (ba (ascii ctx)) (ba (ascii prof)) 32)

/-- `HashTag::for_profile("{OPENING_PROFILE}/{role}")`'s column, leaf and node keys. -/
def roleTag (r : Role) : MTag :=
  let p := openingProfile ++ "/" ++ r.name
  ⟨some (derive ctxColumn p), some (derive ctxLeaf p), some (derive ctxNode p)⟩

def allRoles : List Role := [.a, .h, .joint, .w2, .w3, .w4, .baseMask]

/-! ## Hex -/

def hexVal (c : UInt8) : Option ℕ :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c.toNat - 87)
  else none

/-- Hex to bytes, by an index loop (corpus lines run to many megabytes). `-` is empty. -/
def hexBytes (s : String) : Option (Array UInt8) := Id.run do
  if s = "-" then return some #[]
  let b := s.toUTF8
  if b.size % 2 ≠ 0 then return none
  let mut out : Array UInt8 := Array.mkEmpty (b.size / 2)
  for i in [0:b.size / 2] do
    match hexVal b[2 * i]!, hexVal b[2 * i + 1]! with
    | some x, some y => out := out.push (UInt8.ofNat (16 * x + y))
    | _, _ => return none
  return some out

def leAt (a : Array UInt8) (o : ℕ) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for j in [0:8] do
    v := v ||| ((a[o + j]!).toUInt64 <<< (8 * j).toUInt64)
  return v

/-- A list of `Fp2` from hex (16 bytes each, `c0` then `c1`, raw limbs). -/
def fp2sOf (s : String) : Option (List Fp2) := do
  let a ← hexBytes s
  if a.size % 16 ≠ 0 then none
  else some ((List.range (a.size / 16)).map fun i => ⟨⟨leAt a (16 * i)⟩, ⟨leAt a (16 * i + 8)⟩⟩)

def digOfHex (s : String) : Option Dig := do
  let a ← hexBytes s
  digOf? a.toList

def fp2Of (s : String) : Option Fp2 := do
  let l ← fp2sOf s
  match l with
  | [x] => some x
  | _ => none

/-- Base-field words from hex (8 bytes each, raw limbs). -/
def fpsOf (s : String) : Option (List Fp) := do
  let a ← hexBytes s
  if a.size % 8 ≠ 0 then none
  else some ((List.range (a.size / 8)).map fun i => ⟨leAt a (8 * i)⟩)

/-- Digests from hex (32 bytes each). -/
def digsOf (s : String) : Option (List Dig) := do
  let a ← hexBytes s
  if a.size % 32 ≠ 0 then none
  else (List.range (a.size / 32)).mapM fun i => digOf? ((a.extract (32 * i) (32 * i + 32)).toList)

def roleOf : String → Option Role
  | "A" => some .a
  | "H" => some .h
  | "Joint" => some .joint
  | "W2" => some .w2
  | "W3" => some .w3
  | "W4" => some .w4
  | "BaseMask" => some .baseMask
  | _ => none

/-- An outer transcript: state, counter, key (`N` for none). -/
def trOf (st ctr key : String) : Option Tr := do
  let s ← digOfHex st
  let c ← ctr.toNat?
  let k ← if key = "N" then some none else (digOfHex key).map some
  pure ⟨s, UInt64.ofNat c, k⟩

/-! ## The per-proof data -/

structure PData where
  form : String := ""
  shp : List (String × Shp) := []
  allowZero : Bool := true
  nttLog : ℕ := 0
  evalSites : ℕ := 0
  roots : List Dig := []
  va : List Fp2 := []
  vh : List Fp2 := []
  sites : List SiteJ := []
  trial : Option (Dig × ℕ) := none
  ctx : Option Dig := none
  child : Option (Dig × ℕ) := none
  first : List UInt8 := []
  b2 : Option Batch := none
  w2Root : Option Dig := none
  /-- the block's bound batch: its target and weighted terms (D98 milestone 2) -/
  bterms : Option (Fp2 × List TermJ) := none
  /-- the block's decoded first rung: W2 root, U sum, round words -/
  bfold : Option (Dig × Fp2 × List Fp2) := none
  /-- the block's decoded old columns -/
  bcols : List OldCol := []

def PData.shape (d : PData) (slot : String) : Option Shp := (d.shp.find? (·.1 = slot)).map (·.2)

def PData.later (d : PData) : Option LaterGeo := do
  pure ⟨← d.shape "w2", ← d.shape "w3", ← d.shape "w4"⟩

structure St where
  proofs : List (String × PData) := []
  checks : ℕ := 0
  fails : ℕ := 0
  ok : ℕ := 0
  dec : ℕ := 0
  ver : ℕ := 0
  msgs : Array String := #[]

def St.record (s : St) (good : Bool) (msg : String) : St :=
  { s with checks := s.checks + 1, fails := if good then s.fails else s.fails + 1,
           msgs := if good then s.msgs else s.msgs.push msg }

def St.get (s : St) (pid : String) : PData := ((s.proofs.find? (·.1 = pid)).map (·.2)).getD {}

def St.set (s : St) (pid : String) (f : PData → PData) : St :=
  let d := f (s.get pid)
  { s with proofs := (pid, d) :: s.proofs.filter (·.1 ≠ pid) }

/-! ## The mutant (negative control): BASE without the mask column's authentication -/

section Mutant

variable (H : HIn → Dig) (tags : Role → MTag) (nttLog : ℕ)

def verifyBaseMutant (s : Shp) (root : Dig) (b : Batch) (p : BaseP) : Option Tr := do
  guard (s.role = .w4 ∧ s.rows = 1 ∧ b.rows = 1 ∧ b.width = s.width ∧ b.weights.length = s.width)
  guard (canon p.maskTarget = true)
  let t := b.tr.absorb H (ascii "b6b-base-geometry") s.bytes
  let t := t.absorb H (ascii "b6b-base-data-root") root.toList
  let t := t.absorb H (ascii "b6b-base-independent-mask-root") p.maskRoot.toList
  let t := t.absorbFp2 H (ascii "b6b-base-targets") [b.target, p.maskTarget]
  let (lam, t) ← drawField H t b.allowZero
  guard (p.msg.length = s.width ∧ p.pads.length = s.pads)
  guard ((p.msg ++ p.pads).all canon = true)
  let t := t.absorbFp2 H (ascii "b6b-base-masked-message") p.msg
  let t := t.absorbFp2 H (ascii "b6b-base-masked-pads") p.pads
  let (pos, t) ← t.challengeIndices H s.checks s.domain
  guard (pos.length = p.cols.length)
  guard (p.maskTarget.add (b.target.mul lam) = dot b.weights p.msg)
  let _ ← (List.zip pos p.cols).mapM fun (q, c) => do
    guard (q = c.pos)
    guard (authenticate H tags s root q c.data = true)
    let d : Fp2 := ⟨c.data.words.getD 0 Fp.zero, c.data.words.getD 1 Fp.zero⟩
    let m : Fp2 := ⟨c.mask.words.getD 0 Fp.zero, c.mask.words.getD 1 Fp.zero⟩
    let r ← generatorAt p.msg p.pads s.codeLog q
    guard ((d.mul lam).add m = r)
    pure ()
  pure t

def laterChainMutant (G : LaterGeo) (w2Root : Dig) (b2 : Batch) (p : LaterTail) : Option Tr := do
  let b3 ← replay H tags nttLog ⟨G.w2, G.w3⟩ w2Root b2 p.second
  let b4 ← replay H tags nttLog ⟨G.w3, G.w4⟩ p.second.nextRoot b3 p.third
  verifyBaseMutant H tags G.w4 p.third.nextRoot b4 p.base

/-- D98 milestone 2, negative control for the executable first rung: J's source columns NOT authenticated. -/
def srcColsNoAuth (s : Shp) (point : List Fp2) (pos : List ℕ) (cols : List Opened) :
    Option (List (ℕ × Fp2 × Fp2)) :=
  (List.zip pos cols).mapM fun x => do
    guard (x.1 = x.2.pos)
    let fu ← srcCol ((List.range s.rows).map (eqW point)) s.rows x.2.col.words
    pure (x.1, fu.1, fu.2)

/-- `firstJoint` with `srcColsNoAuth` (the negative control). -/
def firstJointMutant (C : JointCfg) (sites : List SiteJ) : FirstJoint := fun child ws _ fr => do
  let s := C.geo.src
  guard (sites ≠ [])
  let (tgt, ts) ← claimBatch s.rowVars s.width true [(0, sites.map fun c => (c.terms, c.value))] ws
  guard (fr.fold.rounds.length = s.rowVars)
  guard (canon fr.fold.maskSum = true)
  let t := (child.absorbFp2 H (ascii "joint-classifier-fold-target") [tgt]).absorbFp2 H
    (ascii "joint-classifier-fold-mask-sum") [fr.fold.maskSum]
  let (eps, t) ← drawField H t true
  let (point, ptarget, t, _) ← foldRounds H fr.fold.rounds [] (fr.fold.maskSum.add (eps.mul tgt)) t []
  let t := t.absorb H (ascii "joint-classifier-w2-root-before-source-columns") fr.nextRoot.toList
  let (pos, t) ← t.challengeIndices H s.checks s.domain
  guard (pos.length = fr.cols.length)
  let gens ← srcColsNoAuth s point pos fr.cols
  firstBatchW H C.nttLog s s.maskWords C.geo.later.w2 (jointT3 H t ptarget gens)
    (ascii "joint-classifier-w2-bat-weights") eps ptarget point ts gens true

end Mutant

/-! ## One case -/

def showV : Option (String × Option (Dig × UInt64)) → String
  | some (v, some (d, c)) => s!"{v} {(d.toList.take 4)} {c}"
  | some (v, none) => v
  | none => "?"

def applyBlockMod (m : String) (va : List Fp2) : List Fp2 :=
  if m = "va0+1" then (match va with | x :: r => x.add Fp2.one :: r | [] => []) else va

def applySiteMod (m : String) (ss : List SiteJ) : List SiteJ :=
  match m, ss with
  | "v0+1", x :: r => { x with value := x.value.add Fp2.one } :: r
  | "v0nc", x :: r => { x with value := ⟨⟨P64⟩, x.value.c1⟩ } :: r
  | "drop", _ => ss.take (ss.length - 1)
  | "swap01", x :: y :: r => y :: x :: r
  | _, _ => ss

/-- The block's decoded first rung from the corpus. -/
def PData.rung (d : PData) : Option FirstRungP := do
  let (w2r, ms, rw) ← d.bfold
  let rounds := (List.range (rw.length / 2)).map fun i => (rw.getD (2 * i) Fp2.zero, rw.getD (2 * i + 1) Fp2.zero)
  pure ⟨w2r, ⟨ms, rounds⟩, d.bcols⟩

/-- The block's executable first rung on the corpus (D98 milestone 2). The Rust's `SourceClaims` keep their claims
private, so the corpus gives the BOUND batch (target and weighted terms): it is handed to `firstBlockReplay` as one
A claim of draw 1 and an empty H claim of draw 1, which `claimBatch` turns back into exactly that batch. The bind's
own draws are therefore not compared here (J's corpus compares `claimBatch` with the draws); everything after the batch
is: `start`, the rounds, the positions, both columns' authentication, the targets and the BAT. The decoder is
`FirstWire::decode`'s output from the corpus, returned for the stand-in bytes only. -/
def firstOfBlock (fmode : ℕ) (tags : Role → MTag) (kOpen : Dig) (d : PData) : Option (FirstBlock FirstRungP) := do
  let fa ← d.shape "a"
  let fh ← d.shape "h"
  let w2 ← d.shape "w2"
  let (tgt, ts) ← d.bterms
  let rung ← d.rung
  let G : FirstGeo := ⟨fa, fh, w2⟩
  let src : BlockSrc := ⟨[(ts, tgt)], [([], Fp2.zero)], true⟩
  let auth : Role → MTag := if fmode = 2 then fun _ => MTag.legacy else tags
  pure { decode := fun _ _ fb => if fb = d.first then some rung else none
         w2Root := FirstRungP.w2Root
         replay := fun c _ a h p => firstBlockReplay blake3H auth G kOpen d.nttLog d.allowZero src c
           [Fp2.one, Fp2.one] a h p }

/-- J's source rung is small enough for the executable first rung's direct generator weights (the installed `JI`,
`2^19` wide with 275 checks, is not: about `1.4·10^8` list cells; it keeps the stand-in). -/
def smallSrc (src : Shp) : Bool := src.width * src.checks ≤ 2 ^ 16

/-- The Lean verdict of one case: the stage (`DEC`, `VER`, `OK`) and the new outer transcript. `fmode`: 0 the
abstract first rung (the Rust's W2 batch handed back), 1 the executable `firstJoint`, 2 its
negative control `firstJointMutant`. -/
def leanCase (mutant : Bool) (fmode : ℕ) (tags : Role → MTag) (kOpen kJoint : Dig) (d : PData) (outer : Tr)
    (m : String) (bytes : List UInt8) : Option (String × Option (Dig × UInt64)) := do
  let G ← d.later
  let b2 ← d.b2
  let w2r ← d.w2Root
  let res : Option (Option Tr) := (if d.form = "T" then do
      let C : BlockCfg := ⟨G, d.allowZero, kOpen, d.nttLog⟩
      let aR ← d.roots.head?
      let hR ← d.roots.getLast?
      let ctx ← d.ctx
      let stubB : FirstBlock FirstRungP :=
        { decode := fun _ _ fb => if fb = d.first then some ⟨w2r, ⟨Fp2.zero, []⟩, []⟩ else none
          w2Root := fun _ => w2r
          replay := fun c _ a h _ => if c = ctx ∧ a = aR ∧ h = hR then some b2 else none }
      let first : FirstBlock FirstRungP :=
        if fmode = 0 then stubB else (firstOfBlock fmode tags kOpen d).getD stubB
      match decodeTower G (first.decode aR hR) bytes with
      | none => none
      | some (fb, tail) =>
        if mutant then
          pure (do
            let (trial, parent, ws) ← bindBlock blake3H kOpen outer aR hR (applyBlockMod m d.va) d.vh d.allowZero
            let b ← first.replay (context blake3H kOpen G parent) ws aR hR fb
            let t ← laterChainMutant blake3H tags d.nttLog G (first.w2Root fb) b tail
            pure (absorbTerminal blake3H trial t))
        else pure (towerVerify blake3H tags C first outer aR hR (applyBlockMod m d.va) d.vh bytes)
    else do
      let src ← d.shape "src"
      let J : JointGeo := ⟨src, G⟩
      let C : JointCfg := ⟨J, d.evalSites, kJoint, d.nttLog⟩
      let root ← d.roots.head?
      let (ch, cc) ← d.child
      let (fExp, _) ← rdLater src.cols src.rowVars d.first
      let sites := applySiteMod m d.sites
      let stub : FirstJoint := fun c _ r fr =>
        if c.state = ch ∧ c.counter.toNat = cc ∧ r = root ∧ fr = fExp then some b2 else none
      let first : FirstJoint :=
        if fmode = 1 ∧ smallSrc src then firstJoint blake3H tags C sites
        else if fmode = 2 ∧ smallSrc src then firstJointMutant blake3H C sites
        else stub
      match decodeJoint J bytes with
      | none => none
      | some (fr, tail) =>
        if mutant then
          pure (do
            let (trial, child, ws) ← bindJoint blake3H kJoint J d.evalSites outer root sites
            let b ← first child ws root fr
            let t ← laterChainMutant blake3H tags d.nttLog G fr.nextRoot b tail
            pure (absorbTerminal blake3H trial t))
        else pure (jointVerify blake3H tags C first outer root sites bytes))
  match res with
  | none => pure ("DEC", none)
  | some none => pure ("VER", none)
  | some (some t) => pure ("OK", some (t.state, t.counter))

/-- The honest bind's clone and child against the Rust's. -/
def bindAgrees (kOpen kJoint : Dig) (d : PData) (outer : Tr) : Bool := Id.run do
  let some (ts, tc) := d.trial | return false
  if d.form = "T" then
    let some G := d.later | return false
    let some ctx := d.ctx | return false
    match d.roots with
    | [a, h] =>
      match bindBlock blake3H kOpen outer a h d.va d.vh d.allowZero with
      | some (t, parent, _) => return t.state = ts ∧ t.counter.toNat = tc ∧ context blake3H kOpen G parent = ctx
      | none => return false
    | _ => return false
  else
    let some src := d.shape "src" | return false
    let some G := d.later | return false
    let some (cs, cc) := d.child | return false
    match d.roots with
    | [r] =>
      match bindJoint blake3H kJoint ⟨src, G⟩ d.evalSites outer r d.sites with
      | some (t, ch, _) => return t.state = ts ∧ t.counter.toNat = tc ∧ ch.state = cs ∧ ch.counter.toNat = cc
      | none => return false
    | _ => return false

/-- **The executable first rung against the Rust's** (D98 milestone 2): from the Lean bind's child and draws, J's
`firstJoint` on the decoded source rung gives exactly the Rust's W2 batch (rows, width, target, transcript state,
counter and key, zero policy, every weight). -/
def firstAgrees (tags : Role → MTag) (kJoint : Dig) (d : PData) (outer : Tr) : Bool := Id.run do
  let some src := d.shape "src" | return false
  let some G := d.later | return false
  let some b2 := d.b2 | return false
  let some w2r := d.w2Root | return false
  let some (fr, _) := rdLater src.cols src.rowVars d.first | return false
  let C : JointCfg := ⟨⟨src, G⟩, d.evalSites, kJoint, d.nttLog⟩
  match d.roots with
  | [r] =>
    match bindJoint blake3H kJoint ⟨src, G⟩ d.evalSites outer r d.sites with
    | some (_, ch, ws) =>
      match firstJoint blake3H tags C d.sites ch ws r fr with
      | some b => return b.rows = b2.rows ∧ b.width = b2.width ∧ b.target = b2.target ∧ b.tr.state = b2.tr.state
          ∧ b.tr.counter = b2.tr.counter ∧ b.tr.key = b2.tr.key ∧ b.allowZero = b2.allowZero ∧ b.weights = b2.weights
          ∧ fr.nextRoot = w2r
      | none => return false
    | none => return false
  | _ => return false

/-- **The block's executable first rung against the Rust's**: from the Lean bind's child digest, `firstBlockReplay`
on the corpus's decoded rung and bound batch gives exactly the Rust's W2 batch. -/
def firstAgreesBlock (tags : Role → MTag) (kOpen : Dig) (d : PData) (outer : Tr) : Bool := Id.run do
  let some G := d.later | return false
  let some b2 := d.b2 | return false
  let some f := firstOfBlock 1 tags kOpen d | return false
  let some rung := d.rung | return false
  let some w2r := d.w2Root | return false
  match d.roots with
  | [a, h] =>
    match bindBlock blake3H kOpen outer a h d.va d.vh d.allowZero with
    | some (_, parent, ws) =>
      match f.replay (context blake3H kOpen G parent) ws a h rung with
      | some b => return b.rows = b2.rows ∧ b.width = b2.width ∧ b.target = b2.target ∧ b.tr.state = b2.tr.state
          ∧ b.tr.counter = b2.tr.counter ∧ b.tr.key = b2.tr.key ∧ b.allowZero = b2.allowZero ∧ b.weights = b2.weights
          ∧ rung.w2Root = w2r
      | none => return false
    | none => return false
  | _ => return false

/-! ## Parsing the lines -/

def parseTerms : ℕ → List String → Option (List TermJ × List String)
  | 0, r => some ([], r)
  | n + 1, row :: col :: lg :: coef :: pt :: r => do
    let point ← if pt = "N" then some none else if pt = "E" then some (some []) else (fp2sOf pt).map some
    let t : TermJ := ⟨← row.toNat?, ← col.toNat?, ← lg.toNat?, ← fp2Of coef, point⟩
    let (ts, r') ← parseTerms n r
    pure (t :: ts, r')
  | _ + 1, _ => none

def step (mutant : Bool) (fmode : ℕ) (tags : Role → MTag) (kOpen kJoint : Dig) (s : St) (line : String) : St :=
  let w := (line.splitOn " ").filter (· ≠ "")
  let bad := s.record false s!"unparsed: {line.take 120}"
  match w with
  | ["J5", "corpus", "v1"] => s
  | ["PROOF", pid, form] => s.set pid fun d => { d with form := form }
  | ["SHP", pid, slot, role, rows, width, pads, checks, cl] =>
    match roleOf role, rows.toNat?, width.toNat?, pads.toNat?, checks.toNat?, cl.toNat? with
    | some r, some a, some b, some c, some e, some f =>
      s.set pid fun d => { d with shp := d.shp ++ [(slot, ⟨r, a, b, c, e, f⟩)] }
    | _, _, _, _, _, _ => bad
  | ["CFG", pid, az, nl] =>
    match nl.toNat? with
    | some n => s.set pid fun d => { d with allowZero := az = "1", nttLog := n }
    | none => bad
  | ["JCFG", pid, es] =>
    match es.toNat? with
    | some n => s.set pid fun d => { d with evalSites := n }
    | none => bad
  | ["ROOTS", pid, a, h] =>
    match digOfHex a, digOfHex h with
    | some x, some y => s.set pid fun d => { d with roots := [x, y] }
    | _, _ => bad
  | ["ROOT", pid, r] =>
    match digOfHex r with
    | some x => s.set pid fun d => { d with roots := [x] }
    | none => bad
  | ["VALS", pid, a, h] =>
    match fp2sOf a, fp2sOf h with
    | some x, some y => s.set pid fun d => { d with va := x, vh := y }
    | _, _ => bad
  | "SITE" :: pid :: _ :: kind :: lok :: v :: nt :: rest =>
    match fp2Of v, nt.toNat? with
    | some val, some n =>
      match parseTerms n rest with
      | some (ts, []) =>
        let k := if kind = "N" then none else kind.toNat?
        s.set pid fun d => { d with sites := d.sites ++ [⟨lok = "1", k, val, ts⟩] }
      | _ => bad
    | _, _ => bad
  | ["TRIAL", pid, st, c] =>
    match digOfHex st, c.toNat? with
    | some x, some n => s.set pid fun d => { d with trial := some (x, n) }
    | _, _ => bad
  | ["CTX", pid, c] =>
    match digOfHex c with
    | some x => s.set pid fun d => { d with ctx := some x }
    | none => bad
  | ["CHILD", pid, st, c] =>
    match digOfHex st, c.toNat? with
    | some x, some n => s.set pid fun d => { d with child := some (x, n) }
    | _, _ => bad
  | ["FIRST", pid, b] =>
    match hexBytes b with
    | some x => s.set pid fun d => { d with first := x.toList }
    | none => bad
  | ["B2", pid, rows, width, tgt, st, ctr, key, az, w2r] =>
    match rows.toNat?, width.toNat?, fp2Of tgt, trOf st ctr key, digOfHex w2r with
    | some r, some wd, some t, some tr, some w2 =>
      s.set pid fun d => { d with b2 := some ⟨r, wd, [], t, tr, az = "1"⟩, w2Root := some w2 }
    | _, _, _, _, _ => bad
  | "BTERMS" :: pid :: tgt :: n :: rest =>
    match fp2Of tgt, n.toNat? with
    | some t, some k =>
      match parseTerms k rest with
      | some (ts, []) => s.set pid fun d => { d with bterms := some (t, ts) }
      | _ => bad
    | _, _ => bad
  | ["BFOLD", pid, w2r, ms, rw] =>
    match digOfHex w2r, fp2Of ms, fp2sOf rw with
    | some r, some m, some w => s.set pid fun d => { d with bfold := some (r, m, w) }
    | _, _, _ => bad
  | ["BCOL", pid, ix, aw, asl, ap, hw, hsl, hp] =>
    match ix.toNat?, fpsOf aw, digOfHex asl, digsOf ap, fpsOf hw, digOfHex hsl, digsOf hp with
    | some i, some a1, some a2, some a3, some h1, some h2, some h3 =>
      s.set pid fun d => { d with bcols := d.bcols ++ [⟨i, ⟨a1, a2, a3⟩, ⟨h1, h2, h3⟩⟩] }
    | _, _, _, _, _, _, _ => bad
  | ["B2W", pid, ws] =>
    match fp2sOf ws with
    | some x => s.set pid fun d => { d with b2 := d.b2.map fun b => { b with weights := x } }
    | none => bad
  | ["CASE", pid, name, m, st, ctr, key, verdict, nst, nctr, _, bytes] =>
    let d := s.get pid
    match trOf st ctr key, hexBytes bytes with
    | some outer, some b =>
      let want : String × Option (Dig × UInt64) :=
        if verdict = "OK" then
          (verdict, (digOfHex nst).bind fun x => nctr.toNat?.map fun n => (x, UInt64.ofNat n))
        else (verdict, none)
      let got := leanCase mutant fmode tags kOpen kJoint d outer m b.toList
      let s := s.record (got == some want) s!"CASE {pid} {name}: Rust {showV (some want)}, Lean {showV got}"
      let s := if name = "honest" then
          s.record (bindAgrees kOpen kJoint d outer) s!"BIND {pid}: the Lean bind's clone/child differ from the Rust's"
        else s
      let s := if name = "honest" ∧ fmode = 1 ∧ d.form = "J" ∧ (d.shape "src").all smallSrc then
          s.record (firstAgrees tags kJoint d outer) s!"FIRST {pid}: the Lean first rung's W2 batch differs from the Rust's"
        else s
      let s := if name = "honest" ∧ fmode = 1 ∧ d.form = "T" then
          s.record (firstAgreesBlock tags kOpen d outer)
            s!"FIRST {pid}: the Lean block first rung's W2 batch differs from the Rust's"
        else s
      if verdict = "OK" then { s with ok := s.ok + 1 }
      else if verdict = "DEC" then { s with dec := s.dec + 1 } else { s with ver := s.ver + 1 }
    | _, _ => bad
  | _ => bad

end ZK60.B6b.TowerExec.CorpusCheck

open ZK60.B6b.TowerExec ZK60.B6b.TowerExec.CorpusCheck in
def main (args : List String) : IO UInt32 := do
  let path := args.headD "j5_corpus.txt"
  let mutant := args.contains "--mutant"
  let fmode := if args.contains "--first" then 1 else if args.contains "--first-mutant" then 2 else 0
  let tagList := allRoles.map fun r => (r, roleTag r)
  let tags : Role → ZK60.Exec.MTag := fun r => ((tagList.find? (·.1 = r)).map (·.2)).getD ZK60.Exec.MTag.legacy
  let kOpen := derive ctxTranscript openingProfile
  let kJoint := derive ctxTranscript jointOpening
  let lines ← IO.FS.lines path
  let mut s : St := {}
  for l in lines do
    if !l.all Char.isWhitespace then
      s := step mutant fmode tags kOpen kJoint s l
  for m in s.msgs.toList.take 40 do
    IO.println s!"FAILED {m}"
  let fm := if fmode = 1 then " (EXECUTABLE FIRST RUNG on J's small proofs and the block)"
    else if fmode = 2 then " (FIRST-RUNG MUTANT: J's source columns not authenticated, the block's under a wrong tag)"
    else ""
  IO.println s!"J5CorpusCheck{if mutant then " (MUTANT: BASE without the mask column's authentication, negative \
    control)" else ""}{fm}: {s.proofs.length} proofs; cases {s.ok} accepted, {s.dec} refused by the decoder, {s.ver} \
    refused by the verifier; {s.checks} checks, {s.fails} failed"
  return (if s.fails = 0 then 0 else 1)

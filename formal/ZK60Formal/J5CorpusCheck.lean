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

`--mutant` is the Lean-side negative control: BASE without the authentication of the independent mask column; it must
disagree with the Rust on the `base_mask_path_flip` cases. It prints `N checks, F failed` and exits nonzero on any
failure. Not imported by the library root (it defines `main`).
-/
import ZK60Formal.B6bTowerExec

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

/-- The Lean verdict of one case: the stage (`DEC`, `VER`, `OK`) and the new outer transcript. -/
def leanCase (mutant : Bool) (tags : Role → MTag) (kOpen kJoint : Dig) (d : PData) (outer : Tr) (m : String)
    (bytes : List UInt8) : Option (String × Option (Dig × UInt64)) := do
  let G ← d.later
  let b2 ← d.b2
  let w2r ← d.w2Root
  let res : Option (Option Tr) := (if d.form = "T" then do
      let C : BlockCfg := ⟨G, d.allowZero, kOpen, d.nttLog⟩
      let aR ← d.roots.head?
      let hR ← d.roots.getLast?
      let ctx ← d.ctx
      let first : FirstBlock Unit :=
        { decode := fun _ _ fb => if fb = d.first then some () else none
          w2Root := fun _ => w2r
          replay := fun c _ a h _ => if c = ctx ∧ a = aR ∧ h = hR then some b2 else none }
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
      let first : FirstJoint := fun c _ r fr =>
        if c.state = ch ∧ c.counter.toNat = cc ∧ r = root ∧ fr = fExp then some b2 else none
      match decodeJoint J bytes with
      | none => none
      | some (fr, tail) =>
        let sites := applySiteMod m d.sites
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

/-! ## Parsing the lines -/

def parseTerms : ℕ → List String → Option (List TermJ × List String)
  | 0, r => some ([], r)
  | n + 1, row :: col :: lg :: coef :: pt :: r => do
    let point ← if pt = "N" then some none else if pt = "E" then some (some []) else (fp2sOf pt).map some
    let t : TermJ := ⟨← row.toNat?, ← col.toNat?, ← lg.toNat?, ← fp2Of coef, point⟩
    let (ts, r') ← parseTerms n r
    pure (t :: ts, r')
  | _ + 1, _ => none

def step (mutant : Bool) (tags : Role → MTag) (kOpen kJoint : Dig) (s : St) (line : String) : St :=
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
      let got := leanCase mutant tags kOpen kJoint d outer m b.toList
      let s := s.record (got == some want) s!"CASE {pid} {name}: Rust {showV (some want)}, Lean {showV got}"
      let s := if name = "honest" then
          s.record (bindAgrees kOpen kJoint d outer) s!"BIND {pid}: the Lean bind's clone/child differ from the Rust's"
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
  let tagList := allRoles.map fun r => (r, roleTag r)
  let tags : Role → ZK60.Exec.MTag := fun r => ((tagList.find? (·.1 = r)).map (·.2)).getD ZK60.Exec.MTag.legacy
  let kOpen := derive ctxTranscript openingProfile
  let kJoint := derive ctxTranscript jointOpening
  let lines ← IO.FS.lines path
  let mut s : St := {}
  for l in lines do
    if !l.all Char.isWhitespace then
      s := step mutant tags kOpen kJoint s l
  for m in s.msgs.toList.take 40 do
    IO.println s!"FAILED {m}"
  IO.println s!"J5CorpusCheck{if mutant then " (MUTANT: BASE without the mask column's authentication, negative \
    control)" else ""}: {s.proofs.length} proofs; cases {s.ok} accepted, {s.dec} refused by the decoder, {s.ver} \
    refused by the verifier; {s.checks} checks, {s.fails} failed"
  return (if s.fails = 0 then 0 else 1)

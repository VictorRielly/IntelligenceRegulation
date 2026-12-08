/-
Profile J v2 (D109), the S bundle's item 4 (IN-C covers), part 13: **IN-C's input endpoint at the salted leaf, read at
the stage view, and the token-word pin `hXI` from `SaltEpxJ.CloseInJS`.**

The extractor-generic IN-C covers (`SWCvU.stInUCoverG`, `SWCvL.stInSCoverG` / `stInSDCoverG`) take the input endpoint
as parameters: its semantics `epX`, matrix `XI`, `hepX` (`epX` is `claimSem` of `XI`), `hepL` (locality below every
bound `1 < n`), the token words `tokX` and `hXI` (the token words are `XI`'s entries at the window view). v1 supplies
them by `RunEp.endpointClaim`, `epUxV … 6` and `RunEp.hXI_at_stage_prefix` under v1's `CloseIn`. Here is S's supply,
at the CHECKED salted extractor `SaltEpxJ.epxAtS` (one salted query per leaf):

* **`epUxVS`** (the input endpoint matrix over the view: `SaltEpxJ.exUxS` at the cut the header's position `1` shows,
  decoded at the endpoint code `encGL 8 11 256`, radius `768`), **`endpointClaimS`**, **`endpointClaimS_spec`**
  (`hepX`), **`vwLoc_epUxVS`**, **`endpointClaimS_loc`** (`hepL`);
* `exUxS_view` (the salted matrix on the view's cut is the whole log's: the twin of `ssh_ebUxW_view`),
  `exUxS_of_epxAtS` (on a found opening the matrix entry is the opening's), **`sep_bridge`** (on `decodeIn`'s existence
  branch, `decodeRows` of the salted matrix is the decoded rows: the twin of `ssh_ep_bridge`, through the coding fact
  `ssh_dec_bridge`), **`epUxVS_tokW`** (twin of `epUxV_tokW`);
* **`hXIS_of_closeIn`**, **`hXIS_at_pre0`**: under `CloseInJS` at the statement `s` and the log `lg`, at every
  transcript starting with the classifier header (in particular after the prefix `SWTr.pre0T` of a run, at any block
  stage and tower, whose header is `clsHdrOf hw s`), the endpoint matrix's token entries are `JEpLinkU.jEpW` at
  `JEpLinkSU.jOpsS … lg s`, the token words of `FinalSJ.tokA` (the twins of `RunEp.hXI_of_closeIn` /
  `hXI_at_stage_prefix`; `agree_of_closeIn` is generic in the openings and is used as it is; `epWOf_ep`,
  `epUxVS_tokWO` state the token word in `jEpW`'s form).

No new premise: `CloseInJS` is the bundle's own disjunct (`FinalSJ.InSatA`'s `¬ ClA`). Non-vacuity (`nonVacuitySpec`,
`nonVacuity`), at S's deployed run key and domain (`SWTr.fxCfgS`) and pinned stage tag: `endpointClaimS` is local below
every bound `1 < n`, and at the empty log the salted extraction is zero (`fx_exUxS_nil`); failure control: `CloseInJS`
fails at the empty log (`SaltEpxJ.fx_closeInJS_nil`), so `hXIS_of_closeIn`'s premise is a real constraint.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ
import ZK60Formal.Lib.SegmentRun.JPrivacy.JEpLinkSU
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.SWTr
import ZK60Formal.RunStgShieldEpBridge
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.TokenRun ZK60.Assembly ZK60.StageX
open ZK60.ProtocolClassify ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.Circuit (GF gP)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.SaltEpxJ (epxAtS epxHnS epxHS exUxS epxOpsS epxHnS_at_root exS_hcan
  CloseInJS fx_epxAtS_nil fx_closeInJS_nil)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkU (jEpW epWOf)
open ZK60.Lib.SegmentRun.JPrivacy.JEpLinkSU (jOpsS)
open Code

/-! ## 1. The salted input endpoint at the view -/

section View

variable {K : Type} [Field K] [Algebra GF K] (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (hrS : 32 + 8 * 6 ≤ L)

/-- **THE INPUT ENDPOINT MATRIX OVER THE VIEW AT S**: the checked salted extraction (`exUxS`, six rows, `2^11`
columns, the root read under `abRdIn`) on the cut the header's position `1` shows, decoded row by row at the endpoint
code (`encGL 8 11 256`, radius `768`). The twin of `epUxV … 6`. -/
noncomputable def epUxVS (R : ℕ) (hr : 32 + 8 * R ≤ L) (v : StgVw L) : Fin R → Fin (2 ^ 8 + 256) → K :=
  decodeRows (encGL (K := K) 8 11 256) 768
    (exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hr (N := 2 ^ 11) (v.1 1) v.2)

/-- **IN-C's input endpoint semantics at S** (`epX`): the IO claim's functional applied to `epUxVS`. -/
noncomputable def endpointClaimS (U : K) (v : StgVw L) (z : Exec.Block.ZClaim) : K :=
  claimSem U 6 8 256 (epUxVS (K := K) tag L h64 key domain hs hL 6 hrS v) z

/-- `hepX` at S. -/
theorem endpointClaimS_spec (U : K) :
    ∀ v z, endpointClaimS tag L h64 key domain hs hL hrS U v z =
      claimSem U 6 8 256 (epUxVS (K := K) tag L h64 key domain hs hL 6 hrS v) z := fun _ _ => rfl

/-- `epUxVS` reads the view below `n` when `1 < n`. -/
theorem vwLoc_epUxVS (R : ℕ) (hr : 32 + 8 * R ≤ L) (n : ℕ) (hn : 1 < n) :
    VwLoc n (epUxVS (K := K) tag L h64 key domain hs hL R hr) := by
  intro v v' h1 h2
  have e : exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hr (N := 2 ^ 11) (v.1 1) v.2
      = exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hr (N := 2 ^ 11) (v'.1 1) v'.2 := by
    funext row j
    unfold exUxS epxHS epxHnS
    rw [h1 1 hn, ssh_absAt_eq v.2 v'.2 n 1 hn h2]
  unfold epUxVS
  rw [e]

/-- `hepL` at S, for every bound `1 < n`. -/
theorem endpointClaimS_loc (U : K) {n : ℕ} (hn : 1 < n) :
    VwLoc n (endpointClaimS tag L h64 key domain hs hL hrS U) := by
  intro v v' h1 h2
  funext z
  unfold endpointClaimS
  rw [vwLoc_epUxVS (K := K) tag L h64 key domain hs hL 6 hrS n hn v v' h1 h2]

/-- **The salted matrix read on a view is the run's**: from the log cut at the message a header shows at position `i`,
at that header, it is the matrix read from the whole log at any header showing the same message there (the twin of
`ssh_ebUxW_view`). -/
theorem exUxS_view (rd : List UInt8 → Option Dig) (d i rows N : ℕ) (hr : 32 + 8 * rows ≤ L)
    (Lg : List (QB L × Dig)) (hdr hdr' : List (TItem × Dig)) (x : List UInt8) (r : Dig)
    (hx : Block.absAt hdr i = some x) (hx' : Block.absAt hdr' i = some x) (hrd : rd x = some r) :
    exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N)
        (Block.cutO (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr i) Lg) hdr
      = exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) Lg hdr' := by
  have hfg : ∀ y, Block.absOfC (chainEncB key domain hs L hL) y = some x → absMOf L key domain hs hL rd y = some r :=
    fun y hy => by rw [absMOf, hy, Option.bind_some, hrd]
  funext row j
  unfold exUxS epxHS epxHnS epxAtS
  rw [hx, hx', Option.bind_some, hrd]
  simp only [Block.cutO]
  rw [← ab_cut_coarse _ _ x r hfg Lg]

end View

/-! ## 2. The decoding bridge at the salted extractor -/

section Bridge

variable {K : Type} [Field K] [Fintype K] [Algebra GF K] (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
  (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
  (hrS : 32 + 8 * 6 ≤ L)

/-- **On a found opening the salted matrix's entry is the opening's** (the checked extractor's matrix reads `colGF`). -/
theorem exUxS_of_epxAtS (rd : List UInt8 → Option Dig) (d i rows N : ℕ) (hr : 32 + 8 * rows ≤ L) (r : Dig)
    (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) (hrd : (Block.absAt hdr i).bind rd = some r) (j : Fin N)
    (o : MerkleOpening Dig Dig (ColR rows)) (ho : epxAtS tag L h64 key domain hs hL rd d rows hr r P j.val = some o)
    (row : Fin rows) :
    exUxS (K := K) tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr row j
      = algebraMap GF K (colGF o.col row) := by
  have e : epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr j = some o := by
    show epxHnS tag L h64 key domain hs hL rd d i rows hr P hdr j.val = some o
    rw [epxHnS_at_root tag L h64 key domain hs hL rd d i rows hr P hdr r hrd j.val]
    exact ho
  show algebraMap GF K (exU (epxHS tag L h64 key domain hs hL rd d i rows hr (N := N) P hdr) row j) = _
  rw [exU_spec _ j o e row]

/-- **THE INPUT ENDPOINT'S DECODING BRIDGE AT S**: on `decodeIn`'s existence branch for the checked salted extractor's
openings at the root `r` (on the whole log `P`), the salted matrix read at a header whose position `1` reads as `r`
decodes (endpoint code, radius `768`) to `decodeIn`'s rows, messages then pads (the twin of `ssh_ep_bridge`). -/
theorem sep_bridge {T St Salt : Type} (R dR : ℕ) (hr6 : 32 + 8 * R ≤ L) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin R) (msg : (T → ℕ) → Salt → Fin R → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin R → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (root : St → Dig) (tagc : MTag)
    (r : Dig) (P : List (QB L × Dig)) (hdr : List (TItem × Dig)) (hr : (Block.absAt hdr 1).bind abRdIn = some r)
    (hex : ∃ (Mg : Fin R → Fin (2 ^ 8) → GF) (Pd : Fin R → Fin 256 → GF) (S : Finset (Fin (2 ^ 11))),
      2 ^ 11 ≤ S.card + 768 ∧ ∀ j ∈ S, ∃ o, epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val = some o
        ∧ o.col = (epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).colOf Mg Pd j) :
    decodeRows (encGL (K := K) 8 11 256) 768
        (exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 R hr6 (N := 2 ^ 11) P hdr)
      = fun row t => algebraMap GF K (Fin.append
          (((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).decodeIn
            (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768).1 row)
          (((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).decodeIn
            (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768).2 row) t) := by
  set C := epTokenCommit R dR hpos place msg msg_place pad salt path root tagc with hC
  obtain ⟨S, hS, hag⟩ := C.decodeIn_spec (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768 hex
  refine ssh_dec_bridge _ _ _ S hS (fun j hj row => ?_)
  obtain ⟨o, ho, hoc⟩ := hag j hj
  rw [exUxS_of_epxAtS tag L h64 key domain hs hL abRdIn 11 1 R (2 ^ 11) hr6 r P hdr hr j o ho row, hoc]
  congr 1
  have h1 : colGF (C.colOf (C.decodeIn (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768).1
      (C.decodeIn (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768).2 j) row
      = encWord epPts epForm
        ((C.decodeIn (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768).1 row)
        ((C.decodeIn (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r P j.val) 768).2 row) j := by
    unfold colGF PlaneCommit.colOf
    simp only [List.getElem_ofFn]
    exact Fp.toGF_ofGF _
  refine h1.trans ?_
  rw [encLin_apply]
  unfold encWord
  congr 2 <;> funext i
  · exact (Fin.append_left _ _ _).symm
  · exact (Fin.append_right _ _ _).symm

/-- **ON `decodeIn`'S EXISTENCE BRANCH, THE SALTED ENDPOINT MATRIX AT A TOKEN'S ENTRY IS THE DECODED TOKEN WORD**, at
every header whose position `1` reads as the root `r` (the twin of `epUxV_tokW`). -/
theorem epUxVS_tokW {T St Salt : Type} (R dR : ℕ) (hr6 : 32 + 8 * R ≤ L) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin R) (msg : (T → ℕ) → Salt → Fin R → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin R → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (root : St → Dig) (tagc : MTag)
    (r : Dig) (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) (x : List UInt8)
    (hx : Block.absAt hdr 1 = some x) (hr : abRdIn x = some r)
    (hex : ∃ (Mg : Fin R → Fin (2 ^ 8) → GF) (Pd : Fin R → Fin 256 → GF) (S : Finset (Fin (2 ^ 11))),
      2 ^ 11 ≤ S.card + 768 ∧ ∀ j ∈ S, ∃ o, epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val = some o
        ∧ o.col = (epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).colOf Mg Pd j)
    (t : T) (row : Fin R) (col : Fin (2 ^ 8 + 256)) (hrow : row = place (pos t).1) (hcol : col.val = (pos t).2.val) :
    epUxVS (K := K) tag L h64 key domain hs hL R hr6 (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr)
        row col
      = algebraMap GF K (((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).decodeIn
          (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val) 768).1
          ((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).place (pos t).1) (pos t).2) := by
  subst hrow
  have e1 : (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr).1 1
      = Block.cutO (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr 1) Lg := rfl
  have e2 : (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr).2 = hdr := rfl
  unfold epUxVS
  rw [e1, e2, exUxS_view tag L h64 key domain hs hL abRdIn 11 1 R (2 ^ 11) hr6 Lg hdr hdr x r hx hx hr,
    sep_bridge tag L h64 key domain hs hL R dR hr6 hpos place msg msg_place pad salt path root tagc r Lg hdr
      (by rw [hx, Option.bind_some, hr]) hex]
  obtain ⟨tv, htv⟩ := col
  have ht : tv < 2 ^ 8 := by have := (pos t).2.isLt; simp only at hcol; omega
  have et : (⟨tv, htv⟩ : Fin (2 ^ 8 + 256)) = Fin.castAdd 256 ⟨tv, ht⟩ := rfl
  have ep : (⟨tv, ht⟩ : Fin (2 ^ 8)) = (pos t).2 := Fin.ext hcol
  beta_reduce
  rw [et]
  refine congrArg (algebraMap GF K) ((Fin.append_left _ _ _).trans ?_)
  rw [ep]
  rfl

/-- **The token word read through `JEpLinkU.epWOf` at an endpoint commitment** is the decoded message at the token's
place (by definition). -/
theorem epWOf_ep {T St Salt : Type} (R dR : ℕ) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin R) (msg : (T → ℕ) → Salt → Fin R → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin R → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (root : St → Dig) (tagc : MTag)
    (ops : Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR R))) (e : ℕ) (t : T) :
    epWOf (epTokenCommit R dR hpos place msg msg_place pad salt path root tagc) pos ops e t
      = ((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).decodeIn ops e).1
        ((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).place (pos t).1) (pos t).2 :=
  rfl

/-- **`epUxVS_tokW` at any openings `ops` that ARE the checked salted extractor's**, concluding with the token word
read through `epWOf` (the form of `JEpLinkU.jEpW`). -/
theorem epUxVS_tokWO {T St Salt : Type} (R dR : ℕ) (hr6 : 32 + 8 * R ≤ L) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin R) (msg : (T → ℕ) → Salt → Fin R → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin R → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (root : St → Dig) (tagc : MTag)
    (r : Dig) (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) (x : List UInt8)
    (hx : Block.absAt hdr 1 = some x) (hr : abRdIn x = some r)
    (ops : Fin (2 ^ 11) → Option (MerkleOpening Dig Dig (ColR R)))
    (hops : ∀ j : Fin (2 ^ 11), ops j = epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val)
    (hex : ∃ (Mg : Fin R → Fin (2 ^ 8) → GF) (Pd : Fin R → Fin 256 → GF) (S : Finset (Fin (2 ^ 11))),
      2 ^ 11 ≤ S.card + 768 ∧ ∀ j ∈ S, ∃ o, ops j = some o
        ∧ o.col = (epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).colOf Mg Pd j)
    (t : T) (row : Fin R) (col : Fin (2 ^ 8 + 256)) (hrow : row = place (pos t).1) (hcol : col.val = (pos t).2.val) :
    epUxVS (K := K) tag L h64 key domain hs hL R hr6 (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr)
        row col
      = algebraMap GF K (epWOf (epTokenCommit R dR hpos place msg msg_place pad salt path root tagc) pos ops 768 t) := by
  have e : ops = fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val := funext hops
  subst e
  refine (epUxVS_tokW tag L h64 key domain hs hL R dR hr6 hpos place msg msg_place pad salt path root tagc r Lg hdr x
    hx hr hex t row col hrow hcol).trans ?_
  exact congrArg (algebraMap GF K)
    (epWOf_ep R dR hpos place msg msg_place pad salt path root tagc _ 768 t).symm

/-- **A non-zero decoded word makes the salted endpoint matrix non-zero there** (the twin of `epUxV_nz`): at a header
whose position `1` reads as `r`, if `decodeIn` of the checked salted extractor's openings at `r` is non-zero at
`(row, t)` (`t` a message column), so is `epUxVS` over the view. -/
theorem epUxVS_nz {T St Salt : Type} (R dR : ℕ) (hr6 : 32 + 8 * R ≤ L) {pos : T → Fin dR × Fin (2 ^ 8)}
    (hpos : Function.Injective pos) (place : Fin dR → Fin R) (msg : (T → ℕ) → Salt → Fin R → Fin (2 ^ 8) → GF)
    (msg_place : ∀ v r k, msg v r (place k) = posPlane pos v k) (pad : Salt → Fin R → Fin 256 → GF)
    (salt : Salt → Fin (2 ^ 11) → Dig) (path : Salt → Fin (2 ^ 11) → List Dig) (root : St → Dig) (tagc : MTag)
    (r : Dig) (Lg : List (QB L × Dig)) (hdr : List (TItem × Dig)) (x : List UInt8)
    (hx : Block.absAt hdr 1 = some x) (hr : abRdIn x = some r) (row : Fin R) (t : Fin (2 ^ 8 + 256))
    (ht : t.val < 2 ^ 8)
    (hnz : ((epTokenCommit R dR hpos place msg msg_place pad salt path root tagc).decodeIn
      (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val) 768).1 row ⟨t.val, ht⟩ ≠ 0) :
    epUxVS (K := K) tag L h64 key domain hs hL R hr6 (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr)
      row t ≠ 0 := by
  set C := epTokenCommit R dR hpos place msg msg_place pad salt path root tagc with hC
  by_cases hex : ∃ (Mg : Fin R → Fin (2 ^ 8) → GF) (Pd : Fin R → Fin 256 → GF) (S : Finset (Fin (2 ^ 11))),
      2 ^ 11 ≤ S.card + 768 ∧ ∀ j ∈ S, ∃ o, epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val = some o
        ∧ o.col = C.colOf Mg Pd j
  · have e1 : (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr).1 1
        = Block.cutO (Exec.Block.absOfC (chainEncB key domain hs L hL)) (Block.absAt hdr 1) Lg := rfl
    have e2 : (stgVw (Exec.Block.absOfC (chainEncB key domain hs L hL)) Lg hdr).2 = hdr := rfl
    unfold epUxVS
    rw [e1, e2, exUxS_view tag L h64 key domain hs hL abRdIn 11 1 R (2 ^ 11) hr6 Lg hdr hdr x r hx hx hr,
      sep_bridge tag L h64 key domain hs hL R dR hr6 hpos place msg msg_place pad salt path root tagc r Lg hdr
        (by rw [hx, Option.bind_some, hr]) hex]
    obtain ⟨tv, htv⟩ := t
    have et : (⟨tv, htv⟩ : Fin (2 ^ 8 + 256)) = Fin.castAdd 256 ⟨tv, ht⟩ := rfl
    beta_reduce
    rw [et]
    intro h0
    apply hnz
    exact (Fin.append_left _ _ _).symm.trans
      ((map_eq_zero_iff (algebraMap GF K) (algebraMap GF K).injective).mp h0)
  · exfalso
    apply hnz
    have hd : C.decodeIn (fun j => epxAtS tag L h64 key domain hs hL abRdIn 11 R hr6 r Lg j.val) 768 = (0, 0) := by
      unfold PlaneCommit.decodeIn
      split
      · next h => exact absurd h hex
      · rfl
    rw [hd]
    rfl

end Bridge

/-! ## 3. `hXI` at S from `CloseInJS` -/

section Pin

variable {K : Type} [Field K] [Fintype K] [Algebra GF K] {Hdr : Type} (tag : MTag) (L : ℕ) (h64 : 64 ≤ L)
  (hrS : 32 + 8 * 6 ≤ L) (key : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
  (hL : (startMsg domain).length ≤ L)

/-- **`hXI` AT S ON ANY TRANSCRIPT STARTING WITH THE CLASSIFIER HEADER**: under `CloseInJS` at the statement `s` and the
log `lg`, the salted endpoint matrix's token entries over the view of `lg` are the token words `jEpW` read at the salted
extractor `jOpsS … lg s` (the words of `FinalSJ.tokA`; the twin of `RunEp.hXI_of_closeIn`). -/
theorem hXIS_of_closeIn (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (lg : List (QB L × Dig))
    (H : HIn → Dig) (t0 : Tr) (suffix : List Op)
    (hcl : CloseInJS Hdr tag L h64 hrS key domain hs hL s lg) :
    let τ := opTrace H t0 (clsHdrOf hw s ++ suffix)
    ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < 6) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      epUxVS (K := K) tag L h64 key domain hs hL 6 hrS
          (stgVw (ZK60.Exec.Block.absOfC (chainEncB key domain hs L hL)) lg τ)
          ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩
        = algebraMap GF K (jEpW (Hdr := Hdr) tag (jOpsS Hdr tag L h64 hrS key domain hs hL lg s) t) := by
  let C := shdP_cin Hdr tag
  let ops := jOpsS Hdr tag L h64 hrS key domain hs hL lg s
  have hcan : ∀ j o, ops j = some o → ∀ a ∈ o.col.1, a.Canon :=
    exS_hcan tag L h64 key domain hs hL abRdIn 11 6 hrS lg s
  have hex := C.agree_of_closeIn ops hcan (exX ops) (exX_spec ops) (exU ops) (exU_spec ops) 768 hcl
  intro τ t hr hc
  have ht : t.val < 128 := t.isLt
  have ht8 : t.val < 2 ^ 8 := by omega
  have hx : ZK60.Exec.Block.absAt τ 1 = some (abExpMsg (hw s.hdr).inDig s.inRoot) := rfl
  let row : Fin 6 := ⟨t.val / 2 ^ 8, hr⟩
  let col : Fin (2 ^ 8 + 256) := ⟨t.val % 2 ^ 8, hc⟩
  have hrow : row = shdP_epPlace (shdP_epPos t).1 := Fin.ext (Nat.div_eq_of_lt ht8)
  have hcol : col.val = (shdP_epPos t).2.val := Nat.mod_eq_of_lt ht8
  have he := epUxVS_tokWO (K := K) (T := shieldS0.Tok) (St := ClsStmt Hdr) (Salt := EpxSalt 6) tag L h64 key domain
    hs hL 6 1 hrS shdP_epPos_injective shdP_epPlace
    (epxMsg 6 1 shdP_epPlace shdP_epPos) (epxMsg_place 6 1 shdP_epPlace shdP_epPos shdP_epPlace_injective)
    EpxSalt.pads EpxSalt.salts EpxSalt.paths (ClsStmt.inRoot (Hdr := Hdr)) tag
    s.inRoot lg τ (abExpMsg (hw s.hdr).inDig s.inRoot) hx (abRdIn_expMsg _ _) ops (fun _ => rfl) hex t
    ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩ hrow hcol
  exact he

open ZK60.J ZK60.J.Run ZK60.J.Blk
open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (bindPreT pre0T)
variable {SrcC Bytes InSeg OutSeg Blk WideClaims JointProof : Type}
  {E : (QB L → Dig) → Entry (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {R : (QB L → Dig) → RunSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {I : (QB L → Dig) → StageSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {JT : (QB L → Dig) → ZK60.B6b.TowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig WideClaims JointProof}
  {l : ℕ} {segs : (QB L → Dig) → List Bytes}
  {Bk : BlockSteps (jSig SrcC Bytes InSeg OutSeg Blk WideClaims JointProof)}
  {BT : ZK60.B6b.BlockTowerIface Tr (SrcC × Dig × List Fp2 × Tr) Dig (SrcC × List Fp2 × List Fp2) (List UInt8)}

/-- **`hXI` AT S AFTER THE RUN'S PREFIX** (the twin of `RunEp.hXI_at_stage_prefix`, at any block stage and tower): on a
run whose header is `clsHdrOf hw s`, at the run's operations before block `0` (`SWTr.pre0T`) followed by any tail, the
salted endpoint matrix's token entries over the view of `lg` are `jEpW` at `jOpsS … lg s`, under `CloseInJS` at `s`
and `lg`. This is the cover parameter `hXI` at `XI := epUxVS … 6`, `tokX := FinalSJ.tokA` (at `lg` the prover's own
log). -/
theorem hXIS_at_pre0 (hw : Hdr → ClsHdrW) (s : ClsStmt Hdr) (lg : List (QB L × Dig))
    (Rt : JRt key domain L E R I) (hhdr : Rt.hdr = clsHdrOf hw s) (tailOps : List Op)
    (G : QB L → Dig) (T : ZK60.J.RunTrace (E G) (R G) Bk (I G) BT (JT G) l (segs G))
    (hcl : CloseInJS Hdr tag L h64 hrS key domain hs hL s lg) :
    ∀ (t : shieldS0.Tok) (hr : t.val / 2 ^ 8 < 6) (hc : t.val % 2 ^ 8 < 2 ^ 8 + 256),
      epUxVS (K := K) tag L h64 key domain hs hL 6 hrS
          (stgVw (ZK60.Exec.Block.absOfC (chainEncB key domain hs L hL)) lg
            (opTrace (liftH G) (Tr.newKeyed (liftH G) domain key) (pre0T Rt T ++ tailOps)))
          ⟨t.val / 2 ^ 8, hr⟩ ⟨t.val % 2 ^ 8, hc⟩
        = algebraMap GF K (jEpW (Hdr := Hdr) tag (jOpsS Hdr tag L h64 hrS key domain hs hL lg s) t) := by
  have hp : pre0T Rt T ++ tailOps
      = clsHdrOf hw s ++ (jBindOps (Rt.stmtD G ((R G).state T.tr0)) T.root ++ Rt.inOps T.inSeg ++ tailOps) := by
    unfold pre0T bindPreT
    rw [hhdr]
    simp only [List.append_assoc]
  rw [hp]
  exact hXIS_of_closeIn (K := K) tag L h64 hrS key domain hs hL hw s lg (liftH G) (Tr.newKeyed (liftH G) domain key) _
    hcl

end Pin

/-! ## 4. Non-vacuity -/

section NonVac

/-- **Fixture.** At the empty log the salted extractor finds nothing, so the salted matrix is zero. -/
theorem fx_exUxS_nil {K : Type} [Field K] [Algebra GF K] (tag : MTag) (L : ℕ) (h64 : 64 ≤ L) (key : Option Dig)
    (domain : List UInt8) (hs : decodeLink (startMsg domain) = none) (hL : (startMsg domain).length ≤ L)
    (hrS : 32 + 8 * 6 ≤ L) (hdr : List (TItem × Dig)) :
    exUxS (K := K) tag L h64 key domain hs hL abRdIn 11 1 6 hrS (N := 2 ^ 11) [] hdr = 0 := by
  funext row j
  unfold exUxS epxHS epxHnS
  rcases (Block.absAt hdr 1).bind abRdIn with _ | r
  · simp [exU]
  · simp only [fx_epxAtS_nil, exU, Option.map_none, Option.getD_none, map_zero]
    rfl

open ZK60.Lib.SegmentRun.JRunSoundClosure.SWTr (fxCfgS fx_hsS fx_hLS)

theorem fx_h64S : 64 ≤ 2 ^ 20 := by norm_num

theorem fx_hrSS : 32 + 8 * 6 ≤ 2 ^ 20 := by norm_num

/-- The component's non-vacuity at S's deployed run key and domain (`SWTr.fxCfgS`), query bound `2^20`, at a stage tag
key-separated from the run key (S's pinned stage tag, `DeployedV2Inst.jDeployedConfigS_keySep`): S's input endpoint
semantics `endpointClaimS` is local below every bound `1 < n` (the covers' `hepL`), and the salted extraction is zero at
the empty log; failure control: `CloseInJS` (the premise of `hXIS_*`) fails at the empty log. -/
noncomputable def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := MTag
  premises tag := ZK60.HonestShield.KeySep tag fxCfgS.key
  honestAccepts tag := (∀ (U : GF) (n : ℕ), 1 < n →
      VwLoc n (endpointClaimS tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS U))
    ∧ (∀ hdr : List (TItem × Dig),
      exUxS (K := GF) tag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS abRdIn 11 1 6 fx_hrSS
        (N := 2 ^ 11) [] hdr = 0)
    ∧ ∀ s : ClsStmt Unit,
      ¬ CloseInJS Unit tag (2 ^ 20) fx_h64S fx_hrSS fxCfgS.key fxCfgS.domain fx_hsS fx_hLS s []

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨fxCfgS.P₀.stageTag, ZK60.Lib.SegmentRun.JPrivacy.DeployedV2Inst.jDeployedConfigS_keySep _,
    fun U _ hn => endpointClaimS_loc fxCfgS.P₀.stageTag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS
      fx_hrSS U hn,
    fun hdr => fx_exUxS_nil fxCfgS.P₀.stageTag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS fx_hrSS hdr,
    fun s => fx_closeInJS_nil fxCfgS.P₀.stageTag (2 ^ 20) fx_h64S fxCfgS.key fxCfgS.domain fx_hsS fx_hLS Unit
      fx_hrSS s⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.SWEp

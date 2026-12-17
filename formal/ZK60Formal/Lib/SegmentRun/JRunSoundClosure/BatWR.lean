/-
D108, the S bundle's shared window system (one owner, the J7 instance lane), piece 4: **the run-key readings of S's
step rule `WfS` that the bind window's `hbh` takes** (`BatSZ.bindHdZ_zJS` / `fstZ_zJS`'s `hokZ`, `hWr`, `hw`), at block
`k`'s profile, from public counts of the block's header.

* **`WfS_run`**: on the run key (`key ≠ some kO`) the rule read at `offS` is `CBHdrJ.wRunJ cIn tl` at offset `0`;
* **`hokZ_WS`**: a header of the form `CBHdrJ.hdrJ P0 bs k d` (`sqN P0 = cIn`, `|bs| = k < 26`, every `bs` of the
  fixed block shape `BsJ`) parses under the rule into whole steps (`zhJ_parse`, `zhJ_ok`);
* **`hcM_WS`**: a block profile with `S = 23`, header squeezes `cIn + 1091·k` and `819` slot squeezes has its `M`
  counter at the gap list's `cMJ 23 156 (gsJ cIn) k`;
* **`hWr_WS`**: on the block's own range `[hdrSq, cM + 2S + 67)` the rule IS the profile's `pr.W` (`CBRun.wRun_hWr`);
* **`hw_cM`**, **`hw_WS`**: at the bind's draw counter `sqN (vSJ …) = cM + (2S + 67)` (`WinBF.vSJ_sq`) the rule
  reads the bind's `156` draws (`CBRun.wRun_bind`).

Premises (public counts of the header and the profile; none carries a conclusion): `key ≠ some kO`, `k < 26`,
`cIn + 28366 < 2^64`, `pr.S = 23`, `pr.hdrSq = cIn + 1091·k`, the slot squeeze count `819`, the header's squeeze count
`sqN o.1.1 = pr.hdrSq`, the slots' squeeze equation `hsh`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): at `cIn = 5`, block `0`, the rule on the run key reads `156` at the
bind's draw counter `cMJ 23 156 (gsJ 5) 0 + 113` (`fxR_bind`); failure control `fxR_open`: on the tower key `some kO`
the offset is not `0` (`offS` reads `cIn + 28366 + gO`), so `key ≠ some kO` is load-bearing. No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinSWf
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinBF
import ZK60Formal.Lib.NonVacuity

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.BatWR

open ZK60 ZK60.Sound ZK60.Exec
open ZK60.Exec.Block
open ZK60.J.Blk
open ZK60.Exec.Link (sqN fullSq shapeSq)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBRun (wRun wRun_hWr wRun_bind cMJ)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdr (parseR BSh)
open ZK60.Lib.SegmentRun.JRunSoundClosure.CBHdrJ (gsJ wRunJ gsJ_length cMJ_J pfxJ_le_J hdrJ BsJ zhJ_ok zhJ_parse)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinSWf (WfS tlWS offS offS_key offS_open)

section Run

variable (cIn gO kr m2 wB : ℕ) (lat : List ℕ) (kO : Dig) (key : Option Dig) (hkey : key ≠ some kO)

include hkey in
/-- **On the run key the rule at `offS` is the run rule at offset `0`.** -/
theorem WfS_run :
    (fun c => WfS cIn gO kr m2 wB lat (c + offS kO cIn gO key)) =
      fun c => wRunJ cIn (tlWS gO kr m2 wB lat) (c + 0) := by
  funext c
  rw [offS_key cIn gO kO key hkey]
  rfl

include hkey in
/-- **`hokZ`**: block `k`'s header `hdrJ P0 bs k d` parses under the rule into whole steps. -/
theorem hokZ_WS (P0 : List Op) (bs : List BSh) (k : ℕ) (d : Dig) (hP0 : sqN P0 = cIn) (hk : bs.length = k)
    (hk26 : k < 26) (hb : BsJ bs) (h64 : cIn + 28366 < 2 ^ 64) (hdr : List Op) (hh : hdr = hdrJ P0 bs k d) :
    Link.StpOK (fun c => WfS cIn gO kr m2 wB lat (c + offS kO cIn gO key)) 0
      (parseR (fun c => WfS cIn gO kr m2 wB lat (c + offS kO cIn gO key)) hdr) := by
  rw [WfS_run cIn gO kr m2 wB lat kO key hkey, hh, zhJ_parse cIn P0 bs k d _ hP0 hk hk26 hb h64]
  exact zhJ_ok cIn P0 bs k d _ hP0 hk hk26 hb h64

variable {SrcC FP : Type} {J : JParams SrcC FP} (pr : JMProf J)

/-- **Block `k`'s `M` counter is the gap list's.** -/
theorem hcM_WS (k : ℕ) (hk26 : k < 26) (hhs : pr.hdrSq = cIn + 1091 * k)
    (hshp : shapeSq J.P 0 J.P.geom.slots = 819) : pr.cM = cMJ 23 156 (gsJ cIn) k := by
  rw [cMJ_J cIn k hk26]
  unfold JMProf.cM
  rw [hhs, hshp]

include hkey in
/-- **`hWr`**: on block `k`'s own range the rule is the profile's. -/
theorem hWr_WS (k : ℕ) (hk26 : k < 26) (hS : pr.S = 23) (hhs : pr.hdrSq = cIn + 1091 * k)
    (hshp : shapeSq J.P 0 J.P.geom.slots = 819) :
    ∀ k', pr.hdrSq ≤ k' → k' < pr.cM + (2 * pr.S + 67) →
      WfS cIn gO kr m2 wB lat (UInt64.ofNat k' + offS kO cIn gO key) = pr.W (UInt64.ofNat k') := by
  rw [offS_key cIn gO kO key hkey]
  exact wRun_hWr 23 156 (gsJ cIn) (tlWS gO kr m2 wB lat) pr (by norm_num) k (by rw [gsJ_length]; exact hk26) hS
    (hcM_WS cIn pr k hk26 hhs hshp) (by rw [hhs]; exact pfxJ_le_J cIn k hk26.le)

include hkey in
/-- **The rule reads `156` at block `k`'s bind draw counter** `cMJ … k + 113`. -/
theorem hw_cM (k : ℕ) (hk26 : k < 26) (h64 : cIn + 28366 < 2 ^ 64) :
    WfS cIn gO kr m2 wB lat (UInt64.ofNat (cMJ 23 156 (gsJ cIn) k + (2 * 23 + 67)) + offS kO cIn gO key) = 156 := by
  rw [offS_key cIn gO kO key hkey, UInt64.add_zero]
  exact wRun_bind 23 156 (gsJ cIn) (tlWS gO kr m2 wB lat) (by norm_num) k (by rw [gsJ_length]; exact hk26)
    (by rw [cMJ_J cIn k hk26]; omega)

include hkey in
/-- **`hw`**: at the bind's draw counter `sqN (vSJ pr o)` the rule reads `156`. -/
theorem hw_WS (k : ℕ) (hk26 : k < 26) (h64 : cIn + 28366 < 2 ^ 64) (hS : pr.S = 23)
    (hhs : pr.hdrSq = cIn + 1091 * k) (hshp : shapeSq J.P 0 J.P.geom.slots = 819) (o : JOut)
    (hsq : sqN o.1.1 = pr.hdrSq) (hsh : fullSq J.P 0 o.2.slots = shapeSq J.P 0 J.P.geom.slots) :
    WfS cIn gO kr m2 wB lat (UInt64.ofNat (sqN (Link.stpsOps (vSJ pr o))) + offS kO cIn gO key) = 156 := by
  rw [WinBF.vSJ_sq pr o hsq hsh, hcM_WS cIn pr k hk26 hhs hshp, hS]
  exact hw_cM cIn gO kr m2 wB lat kO key hkey k hk26 h64

end Run

/-! ## Non-vacuity -/

section NonVac

/-- **Witness**: at `cIn = 5`, block `0`, the run key reads `156` at the bind's draw counter. -/
theorem fxR_bind :
    WfS 5 0 0 2 3 [] (UInt64.ofNat (cMJ 23 156 (gsJ 5) 0 + (2 * 23 + 67)) + offS zeroDig 5 0 none) = 156 :=
  hw_cM 5 0 0 2 3 [] zeroDig none (by simp) 0 (by norm_num) (by norm_num)

/-- **Failure control**: on the tower key the offset is not `0`. -/
theorem fxR_open : offS zeroDig 5 0 (some zeroDig) ≠ 0 := by
  rw [offS_open]
  decide

def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := offS zeroDig 5 0 (some zeroDig) ≠ 0
  honestAccepts _ :=
    WfS 5 0 0 2 3 [] (UInt64.ofNat (cMJ 23 156 (gsJ 5) 0 + (2 * 23 + 67)) + offS zeroDig 5 0 none) = 156

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), fxR_open, fxR_bind⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.BatWR

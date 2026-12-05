/-
D102 step 7, lane J7 WINDOW CORES (profile J, `w16b6j-dev-v1`), piece W26: **the stage windows' round bounds `hR` at
J's installed stage data** (the last named premise of `WinStU.stUPlug_round` / `WinStS.stSPlug_round`): every squeeze
run of the stage's joint list `WinStP.stSxs` (the define draws, then the LogUp run) is round-by-round sound.

* **`stInC_hR`**: IN-C at `Φ = sshΦIC … (jCsIOI … endpointClaim)`, `dg = sshDgI`, `e = shdP_eI`, `Λ = jcsi_ΛI …`: the
  define draws by W16R2's `ssh_inc_rbrC` (its IO-degree premises by `Stages.InC.jcsi_ioDeg`, as
  `Stages.ComposeI.jcsci_inc_bound` builds them), LogUp by `Stages.InCSat.jcsi_lu_rbr`;
* **`stOutC_hR`**: OUT-C at `Φ = sshΦO … (jCsIOO …)`, `dg = sshDgO`, `e = shdP_eO`, `Λ = shd_ΛO …`: the define draws by
  `ssh_outc_rbr` (IO degree by `Stages.OutC.jcso_ioDeg`), LogUp by `stgLkOut_rbr`.

These are the round bounds `Stages.RunFSJ.jcsf_inc_defs_bound` / `jcsf_inc_lk_bound` and `RunFSO`'s twins use inside
their bounds, exported here at the window's list. With `WinCapLS.stInC_he` / `stInC_hd` (`emax = 2^19`) and
`stOutC_he` / `stOutC_hd` (`emax = 2^16`), every premise of `stUPlug_round` is discharged at J's stage data.

Named premises (instance facts, none carrying a conclusion): `StgSame` of the stage polynomials' parameters, the
public `lt ≤ lc`, IN-C's endpoint word count `clog2 inEpWords = 8` and vocabulary bound `V ≤ 2^17`.

Non-vacuity (`nonVacuitySpec`, `nonVacuity`): the LogUp run is a member of the joint list `stSxs` at every stage
parameter, so `stInC_hR` / `stOutC_hR` reach it (`stR_lk_mem`), and the define draws of a stage with a drawing slot are
members too (`stR_def_mem`). No probability bound.

Only `propext`, `Classical.choice`, `Quot.sound`.
-/
import ZK60Formal.Lib.SegmentRun.JRunSoundClosure.WinCvStU

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ZK60.Lib.SegmentRun.JRunSoundClosure.WinStR

open ZK60 ZK60.Exec ZK60.Exec.Link ZK60.Sound ZK60.StageX ZK60.TokenRun
open ZK60.Exec.StageV ZK60.Exec.StageCheck
open ZK60.J.Run
open ZK60.ProtocolClassify
open ZK60.Circuit (gP GF)
open ZK60.RunShape.Shield (shieldS0)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages (jcsEv)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InCSat (jcsi_ΛI jcsi_lu_rbr)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.InC (jcsi_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.OutC (jcso_ioDeg)
open ZK60.Lib.SegmentRun.JRunSoundClosure.Stages.RunEp (endpointClaim endpointClaim_spec)
open ZK60.Lib.SegmentRun.JRunSoundClosure.WinStP (stSxs)
open scoped ENNReal

section Rbr

variable {K : Type} [Field K] [Algebra GF K] [Fintype K] [DecidableEq K] {L : ℕ}

/-- **IN-C'S STAGE SQUEEZE RUNS ARE ROUND-BY-ROUND SOUND** at J's installed data (the define draws at `sshΦIC` with
`dg = sshDgI`, the LogUp run at `jcsi_ΛI` with `e = shdP_eI`). -/
theorem stInC_hR (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (tag : MTag) (h64 : 64 ≤ L) (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P : InPublic shieldS0) (P0 : Block.BlockParams) (Vi : IncV)
    (Epad : Fin P.V → (Fin 12 → Bool) → GF) (n0 hdrLen lc h Q e rA rH : ℕ)
    (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ) (hV : P.V ≤ 2 ^ 17)
    (hPin : ∀ cx, StgSame P0 (Vi.bp cx)) (hlc : Vi.pub.lt ≤ lc) (hlw8 : clog2 Vi.pub.inEpWords = 8) :
    ∀ sx ∈ stSxs kS domain hs hL P0 15 hdrLen
        (sshΦIC U hbij tag h64 P0 Vi n0 hdrLen 15 lc h Q e rA rH
          (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)))
        sshDgI shdP_eI (jcsi_ΛI U tag h64 P Vi.pub Epad hdrLen xJ pos), sx.Rbr := by
  have hIO0 : StgCsIODeg U hbij Vi.pub.epLogN (IncPrivIO0 Vi.pub)
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ pos Vi.pub.epLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 kS domain hs hL U)
      (IncPrivIO0 Vi.pub) (fun p hp _ => le_trans (min_le_left _ _) (le_of_eq (hp.2.trans hlw8)))
  have hIO1 : StgCsIODeg U hbij Vi.geo.bLogN (IncPrivIO1 Vi.pub)
      (jCsIOI U jcsEv xJ pos (endpointClaim tag L h64 kS domain hs hL U)) :=
    jcsi_ioDeg U hbij hU xJ pos Vi.geo.bLogN _ 6 8 256 _ (endpointClaim_spec tag L h64 kS domain hs hL U)
      (IncPrivIO1 Vi.pub) (fun p hp hcm => absurd (hp.1.symm.trans hcm) (by decide))
  intro sx hsx
  rcases List.mem_append.mp hsx with hm | hm
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
    exact ssh_inc_rbrC U hbij tag h64 hU P0 Vi n0 hdrLen 15 lc h Q e rA rH _ _ hPin hlc hIO0 hIO1 k
  · rw [List.mem_singleton] at hm
    subst hm
    exact jcsi_lu_rbr U tag h64 P Vi.pub Epad hdrLen xJ pos hdrLen _ hV

/-- **OUT-C'S STAGE SQUEEZE RUNS ARE ROUND-BY-ROUND SOUND** at J's installed data (the define draws at `sshΦO` with
`dg = sshDgO`, the LogUp run at `shd_ΛO` with `e = shdP_eO`). -/
theorem stOutC_hR (U : K) (hbij : Function.Bijective (ZK60.Hiding.fp2 (F := GF) U)) (hU : U ^ 2 = algebraMap GF K 7)
    (tag : MTag) (h64 : 64 ≤ L) (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (O : OutcPub) (P0 : Block.BlockParams) (Vo : OutcV)
    (n0 hdrLen lc h Q e rA rH : ℕ) (xJ : List (QB L × Dig) → Option (List UInt8) → ℕ → K) (pos : ℕ)
    (hPout : StgSame P0 Vo.bp) (hlc : Vo.pub.lt ≤ lc) :
    ∀ sx ∈ stSxs kS domain hs hL P0 2 hdrLen
        (sshΦO U hbij tag h64 P0 (fun _ => Vo) n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos))
        sshDgO shdP_eO (shd_ΛO U tag h64 O hdrLen), sx.Rbr := by
  intro sx hsx
  rcases List.mem_append.mp hsx with hm | hm
  · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
    exact ssh_outc_rbr U hbij tag h64 hU P0 (fun _ => Vo) n0 hdrLen lc h Q e rA rH (jCsIOO U jcsEv xJ pos) _
      (fun _ => hPout) (fun _ => hlc) (fun _ => jcso_ioDeg U hbij hU xJ pos Vo.geo.bLogN (OutcPrivIO Vo.pub)) k
  · rw [List.mem_singleton] at hm
    subst hm
    exact stgLkOut_rbr hdrLen _ _ _ _

end Rbr

/-! ## Non-vacuity -/

section NonVac

variable {K : Type} [Field K] [Algebra GF K] {L : ℕ}

/-- **The LogUp run is a member of the joint list** (so the `hR` lemmas reach it). -/
theorem stR_lk_mem (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) :
    stgLkSqV m hdrLen e (Block.absOfC (chainEncB kS domain hs L hL)) Λ ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ :=
  List.mem_append_right _ (List.mem_singleton_self _)

/-- **A drawing slot's define draw is a member of the joint list.** -/
theorem stR_def_mem (kS : Option Dig) (domain : List UInt8) (hs : decodeLink (startMsg domain) = none)
    (hL : (startMsg domain).length ≤ L) (P0 : Block.BlockParams) (m hdrLen : ℕ)
    (Φ : StgVw L → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → K) → K) (dg : ℕ → ℕ) (e : ℕ)
    (Λ : StgVw L → List (List UInt8 × K) → Prop) (k : ℕ) (hk : k ∈ stgDrawing P0) :
    stgDefSqV P0 m hdrLen (Block.absOfC (chainEncB kS domain hs L hL)) Φ dg k
      ∈ stSxs kS domain hs hL P0 m hdrLen Φ dg e Λ :=
  List.mem_append_left _ (List.mem_map_of_mem hk)

/-- The component's non-vacuity (gate convention): at the empty domain and key `none`, for every stage parameter, define
and LogUp polynomial over `GF`, the LogUp run is a member of the joint list the `hR` lemmas quantify over. -/
def nonVacuitySpec : ZK60.Lib.NonVacuitySpec.{0} where
  Fixture := Unit
  premises _ := True
  honestAccepts _ := ∀ (P0 : Block.BlockParams)
      (Φ : StgVw 128 → (k : ℕ) → List Fp2 × List (List Fp2) → (Fin (P0.draws k) → GF) → GF)
      (Λ : StgVw 128 → List (List UInt8 × GF) → Prop),
    stgLkSqV 2 0 shdP_eO (Block.absOfC (chainEncB none [] rfl 128 WinStU.fxLU)) Λ
      ∈ stSxs none [] rfl WinStU.fxLU P0 2 0 Φ sshDgO shdP_eO Λ

theorem nonVacuity : ZK60.Lib.NonVacuityWitness nonVacuitySpec :=
  ⟨(), trivial, fun P0 Φ Λ => stR_lk_mem none [] rfl WinStU.fxLU P0 2 0 Φ sshDgO shdP_eO Λ⟩

end NonVac

end ZK60.Lib.SegmentRun.JRunSoundClosure.WinStR

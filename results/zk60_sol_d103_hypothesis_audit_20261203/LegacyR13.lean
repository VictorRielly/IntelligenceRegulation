import ZK60Formal.RunBlkShieldInst

/-! D103 follow-up. Compatibility of the exact legacy R13 bundle with a real
current bundle at an already-fixed transcript. The returned schedules are NOT
claimed valid for every transcript. -/
set_option autoImplicit false
namespace ZK60.D103.Triage
open ZK60 ZK60.Exec ZK60.Exec.Block ZK60.Exec.Link ZK60.Sound
open ZK60.Circuit (GF)
-- A necessary lower bound, not a contradiction for genuine transcripts.
theorem legacyShortNoWitness {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    {Lq : ℕ} {U : K} {D : ZK60.ProtocolClassify.RtKData K Lq} {k : ℕ}
    {lg : List (QB Lq × Dig)} {τ : List (TItem × Dig)}
    {absOf : QB Lq → Option (List UInt8)} {hcard : 78 < Fintype.card K}
    {S : ZK60.Block.BlockShape} {Pb : ZK60.Block.BlockPublic S} {Xin Xout : S.Pos → GF}
    (hshort : τ.length < 4) :
    ¬ Nonempty (ZK60.ProtocolClassify.RdBlkR13 U D k lg τ absOf hcard Pb Xin Xout) := by
  rintro ⟨b⟩
  have hl := b.hlen
  omega

section Legacy
open ZK60.ProtocolClassify

-- The current bundle yields the legacy record at the same transcript and
-- planes, with a schedule specialized to that transcript's header.
-- This does not assert `D'.Valid` or transport a universal run theorem.
noncomputable def legacyFromExtended {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    {Lq : ℕ} {U : K} {D : RtKData K Lq} {k : ℕ}
    {lg : List (QB Lq × Dig)} {τ : List (TItem × Dig)}
    {absOf : QB Lq → Option (List UInt8)} {hcard : 78 < Fintype.card K}
    {S : ZK60.Block.BlockShape} {Pb : ZK60.Block.BlockPublic S} {Xin Xout : S.Pos → GF}
    (b : RdBlkR13B U D k lg τ absOf hcard Pb Xin Xout) :
    Σ d : RtKData K Lq, RdBlkR13 U d k lg τ absOf hcard Pb Xin Xout := by
  let fι := b.fι
  let fπ := b.fπ
  let fκ := b.fκ
  letI := fι
  letI := fπ
  letI := fκ
  let h := hdrX absOf lg b.hdrLen τ
  let sl : DefSched K Lq b.P :=
    ⟨b.DIO.ks, fun cu rt => b.DIO.Gd cu rt h, fun cu rt => b.DIO.Φ cu rt h, b.DIO.dg⟩
  let alk := fun lg' => b.Alk (lg', absAt τ b.hdrLen)
  let mlk := fun lg' => b.mlk (lg', absAt τ b.hdrLen)
  let dl := sl.ks.map (defSq b.P b.hdrLen absOf sl.Φ sl.dg)
  let d : RtKData K Lq := {D with
    r0 := fun i => D.r0 i ++ dl
    lu := fun i => lkSq b.hdrLen absOf alk b.T mlk :: D.lu i }
  refine ⟨d, {
    Ct := b.Ct, Cw := b.Cw, Cg := b.Cg, Cj := b.Cj, Cd := b.Cd, Cf := b.Cf
    fCt := b.fCt, fCw := b.fCw, fCg := b.fCg, fCj := b.fCj, fCd := b.fCd, fCf := b.fCf
    dCt := b.dCt, dCw := b.dCw, dCg := b.dCg, dCj := b.dCj, dCd := b.dCd, dCf := b.dCf
    ls := b.ls, Lay := b.Lay, B := b.B, hWr := b.hWr, h24 := b.h24
    P := b.P, hdrLen := b.hdrLen, sh := b.sh, dt := b.dt, xtE := b.xtE
    enc := b.enc, encHt := b.encHt, hspec := b.hspec, hTok := b.hTok, hHd := b.hHd
    bga := b.bga, rs := b.rs, hdefR := ?_, DIO := sl
    hIOΦ := fun cu rt s hist hs => b.hIOΦ cu rt h s hist hs
    hdefIO := ?_, hIO := b.hIO
    ι := b.ι, π := b.π, κ := b.κ, fι := fι, fπ := fπ, fκ := fκ
    Alk := alk, T := b.T, mlk := mlk, hlu := by simp [d]
    hlen := b.hlen, hTtab := b.hTtab, hcov := b.hcov
  }⟩
  · intro i hi s hs
    have hr := b.hdefR i hi s hs
    refine ⟨?_, hr.2⟩
    rcases hr.1 with hr | hr | hr | hr
    · exact Or.inl (List.mem_append_left _ hr)
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr hr))
  · intro s hs
    refine ⟨Or.inl (List.mem_append_right _ ?_), (b.hdefIO s hs).2⟩
    exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- The exact legacy bundle is inhabited at any concrete Shieldstral R13
run-data point used by the production builder, using a reindexed schedule. -/
theorem legacyWitnessOfShieldRunData {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra GF K]
    {Lq : ℕ} (hL20 : 2 ^ 20 ≤ Lq)
    (Rp : ZK60.RunShape.ClassifyRunPublicP ZK60.RunShape.Shield.shieldS0) (Pk : ℕ → BlockParams)
    (U : K) (D : RtKData K Lq) (k : ℕ) (hk : k < Rp.blks.length)
    (lg : List (QB Lq × Dig)) (τ : List (TItem × Dig)) (absOf : QB Lq → Option (List UInt8))
    (Xin Xout : ZK60.RunShape.Shield.shieldS0.Pos → GF)
    (hsd : ShieldBlkRunData hL20 Rp Pk U D k hk lg τ absOf Xin Xout) :
    ∃ d, Nonempty (RdBlkR13 U d k lg τ absOf (card_K_gt K) Rp.blks[k].pub Xin Xout) := by
  obtain ⟨b⟩ := nonempty_rdBlkR13B_of_shieldBlkRunData hL20 Rp Pk U D k hk lg τ absOf Xin Xout hsd
  rcases legacyFromExtended b with ⟨d, old⟩
  exact ⟨d, ⟨old⟩⟩

end Legacy


#print axioms legacyShortNoWitness
#print axioms legacyFromExtended
#print axioms legacyWitnessOfShieldRunData

end ZK60.D103.Triage

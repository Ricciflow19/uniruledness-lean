import Uniruledness.AbelianCover.MorseBirthWithPrescribedIndices
import Uniruledness.AbelianCover.IndexOrderedMorseBandCut
import Uniruledness.AbelianCover.HeightChangeAtRegularLevels
import Uniruledness.AbelianCover.CompactMorseBandPSC

/-! Across a cubic index-two and index-three birth, a
regular PSC level can be placed between the new critical values. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev J (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

omit [DecidableEq I] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem mfderiv_neg_eq_zero_iff (f : M → ℝ) (x : M) :
    mfderiv (J I) R (-f) x = 0 ↔ mfderiv (J I) R f x = 0 := by
  let D : (I → ℝ) →L[ℝ] ℝ := mfderiv (J I) R (-f) x
  let E : (I → ℝ) →L[ℝ] ℝ := mfderiv (J I) R f x
  have h : D = -E := mfderiv_neg
  change D = 0 ↔ E = 0
  rw [h, neg_eq_zero]

omit [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] in
private theorem neg_preimage_Icc_eq (f : M → ℝ) (l u : ℝ) :
    (-f) ⁻¹' Icc (-u) (-l) = f ⁻¹' Icc l u := by
  ext x
  change (-u ≤ -f x ∧ -f x ≤ -l) ↔ (l ≤ f x ∧ f x ≤ u)
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

set_option maxHeartbeats 11500000 in
set_option maxRecDepth 1500 in
/-- Insert an index-two and index-three pair near a PSC
section in a regular band. The new cut between the two
critical points carries a PSC metric, and every original
critical point retains its germ. -/
theorem exists_psc_cut_between_new_index_two_and_three
    (f : M → ℝ) (hf : ContMDiff (J I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    {l u c : ℝ} (hc : c ∈ Ioo l u)
    (hRegular : ∀ x, f x ∈ Icc l u → mfderiv (J I) R f x ≠ 0)
    {p : M} (hp : f p = c) {O : Set M} (hO : IsOpen O) (hpO : p ∈ O)
    {d : ℕ} (hd : 3 ≤ d) (hDim : Fintype.card I = d + 1)
    (A : RegularLevelAtlas (I := I) (-f) (-c) d) (hPSC : A.HasPositiveScalarCurvature) :
    ∃ (g : M → ℝ) (K : Set M) (x y : M) (c' : ℝ)
      (B : RegularLevelAtlas (I := I) (-g) (-c') d),
      ContMDiff (J I) R ∞ g ∧ (∀ a b, IsCompact (g ⁻¹' Icc a b)) ∧
      IsCompact K ∧ K ⊆ O ∧ EqOn g f Kᶜ ∧ MapsTo f K (Ioo l u) ∧ MapsTo g K (Ioo l u) ∧
      c' ∈ Ioo l u ∧ l < g x ∧ g x < c' ∧ c' < g y ∧ g y < u ∧
      (∀ z, g z = c' → mfderiv (J I) R g z ≠ 0) ∧ B.HasPositiveScalarCurvature ∧
      {z | mfderiv (J I) R g z = 0} = {z | mfderiv (J I) R f z = 0} ∪ {x, y} ∧
      (∀ z, mfderiv (J I) R f z = 0 → g =ᶠ[𝓝 z] f) ∧
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0).det ∧
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g y) 0).det ∧
      morseCriticalIndex (I := I) g x = 2 ∧ morseCriticalIndex (I := I) g y = 3 := by
  let a := (l + c) / 2
  let b := (c + u) / 2
  have ha : l < a := by dsimp [a]; linarith [hc.1]
  have hab : c ∈ Ioo a b := by dsimp [a, b]; exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hb : b < u := by dsimp [b]; linarith [hc.2]
  have hRank : Fintype.card I = (2 + (d - 2)) + 1 := by omega
  obtain ⟨g, K, x, y, hg, hCg, hK, hKO, hEq, hFK, hGK, hax, hxy, hyb, hCrit, hX, hY, hIX, hIY⟩ :=
    exists_morse_birth_of_prescribed_index_at_regular_point f hf hCompact
      (hRegular p (hp.symm ▸ Ioo_subset_Icc_self hc)) hO hpO (hp.symm ▸ hab) hRank
  have hOff (z : M) (hz : mfderiv (J I) R f z = 0) : g =ᶠ[𝓝 z] f := by
    have hn : z ∉ K := fun h => hRegular z
      (Ioo_subset_Icc_self ((Ioo_subset_Ioo ha.le hb.le) (hFK h))) hz
    exact (hK.isClosed.isOpen_compl.eventually_mem hn).mono hEq
  have hOldNo (z : M) (hz : g z ∈ Icc l u) (hz' : mfderiv (J I) R f z = 0) : False := by
    have he : g z = f z := (hOff z hz').eq_of_nhds
    exact hRegular z (he ▸ hz) hz'
  have hOnly (z : M) (hz : g z ∈ Icc l u) (hz' : mfderiv (J I) R g z = 0) : z = x ∨ z = y := by
    have hIn : z ∈ {z | mfderiv (J I) R g z = 0} := hz'
    rw [hCrit] at hIn
    exact hIn.elim (fun h => (hOldNo z hz h).elim) id
  let c' := (g x + g y) / 2
  have hxc : g x < c' := by dsimp [c']; linarith
  have hcy : c' < g y := by dsimp [c']; linarith
  let t := (g x + c') / 2
  have hxt : g x < t := by dsimp [t]; linarith
  have htc : t < c' := by dsimp [t]; linarith
  have hLC : l < c' := ha.trans (hax.trans hxc)
  have hCU : c' < u := hcy.trans (hyb.trans hb)
  have hLT : l < t := ha.trans (hax.trans hxt)
  have hFC (z : M) (hz : g z = c') : mfderiv (J I) R g z ≠ 0 := by
    intro h
    have hBand : g z ∈ Icc l u := hz.symm ▸ ⟨hLC.le, hCU.le⟩
    rcases hOnly z hBand h with rfl | rfl
    · exact hxc.ne hz
    · exact hcy.ne hz.symm
  have hOldNeg (z : M) (hz : (-f) z ∈ Icc (-u) (-l)) : mfderiv (J I) R (-f) z ≠ 0 :=
    fun h => hRegular z (show z ∈ f ⁻¹' Icc l u from neg_preimage_Icc_eq f l u ▸ (show z ∈ (-f) ⁻¹' Icc (-u) (-l) from hz))
      ((mfderiv_neg_eq_zero_iff f z).mp h)
  have hFTop (z : M) (hz : (-f) z = -b) : mfderiv (J I) R (-f) z ≠ 0 :=
    hOldNeg z (hz.symm ▸ ⟨neg_le_neg hb.le, neg_le_neg (ha.trans (hab.1.trans hab.2)).le⟩)
  obtain ⟨A'⟩ := exists_regularLevelAtlas (-f) (-b) d hDim hf.neg hFTop
  have hPSC₁ := A.psc_of_regularBand hf.neg (l := -u) (u := -l)
    ⟨neg_lt_neg hc.2, neg_lt_neg hc.1⟩
    ⟨neg_lt_neg hb, neg_lt_neg (ha.trans (hab.1.trans hab.2))⟩
    ((neg_preimage_Icc_eq f l u).symm ▸ hCompact l u) hOldNeg A' hPSC
  have hTopEq (z : M) : f z = b ↔ g z = b := by
    constructor
    · intro h
      exact (hEq (fun hz => (hFK hz).2.ne h)).trans h
    · intro h
      exact (hEq (fun hz => (hGK hz).2.ne h)).symm.trans h
  have hNegTopEq (z : M) : (-f) z = -b ↔ (-g) z = -b := by
    change -f z = -b ↔ -g z = -b
    rw [neg_inj, neg_inj, hTopEq]
  have hGTop (z : M) (hz : (-g) z = -b) : mfderiv (J I) R (-g) z ≠ 0 := by
    have hz' : g z = b := neg_injective hz
    have hN : z ∉ K := fun h => (hGK h).2.ne hz'
    have hNear : (-g) =ᶠ[𝓝 z] (-f) :=
      ((hK.isClosed.isOpen_compl.eventually_mem hN).mono hEq).mono fun q hq => congrArg Neg.neg hq
    rw [mfderiv_toModel_eq_of_eventuallyEq hNear]
    exact hFTop z ((hNegTopEq z).mpr hz)
  have hGC (z : M) (hz : (-g) z = -c') : mfderiv (J I) R (-g) z ≠ 0 :=
    fun h => hFC z (neg_injective hz) ((mfderiv_neg_eq_zero_iff g z).mp h)
  obtain ⟨G⟩ := exists_regularLevelAtlas (-g) (-b) d hDim hg.neg hGTop
  obtain ⟨B⟩ := exists_regularLevelAtlas (-g) (-c') d hDim hg.neg hGC
  have hOne (z : M) (hz : (-g) z ∈ Icc (-u) (-t)) (hz' : mfderiv (J I) R (-g) z = 0) : z = y := by
    have hi : z ∈ g ⁻¹' Icc t u :=
      neg_preimage_Icc_eq g t u ▸ (show z ∈ (-g) ⁻¹' Icc (-u) (-t) from hz)
    exact (hOnly z ⟨hLT.le.trans hi.1, hi.2⟩ ((mfderiv_neg_eq_zero_iff g z).mp hz')).resolve_left
      (fun he => hxt.not_ge (he ▸ hi.1))
  have hCritY : mfderiv (J I) R g y = 0 := by
    change y ∈ {z | mfderiv (J I) R g z = 0}
    rw [hCrit]
    exact Or.inr (Or.inr rfl)
  have hMorseY : HasPSCMorseChart (I := I) (-g) y d :=
    hasPSCMorseChart_neg_of_morseCriticalIndex g hg hDim hCritY hY (by rw [hIY])
      (by rw [hIY, hDim]; omega)
  have hLocalPSC := psc_of_compact_morseBand (-g) hg.neg hDim
    ((neg_preimage_Icc_eq g t u).symm ▸ hCg t u)
    (fun v hv w hw _ => (hOne v hv.1 hv.2).trans (hOne w hw.1 hw.2).symm)
    (fun z hz hd => (hOne z hz hd).symm ▸ hMorseY)
    ⟨neg_lt_neg hb, neg_lt_neg (htc.trans (hcy.trans hyb))⟩
    ⟨neg_lt_neg hCU, neg_lt_neg htc⟩ (neg_lt_neg (hcy.trans hyb)) hGTop hGC G B
    (A'.psc_of_same_level G hNegTopEq hPSC₁)
  exact ⟨g, K, x, y, c', B, hg, hCg, hK, hKO, hEq,
    hFK.mono_right (Ioo_subset_Ioo ha.le hb.le), hGK.mono_right (Ioo_subset_Ioo ha.le hb.le),
    ⟨hLC, hCU⟩, ha.trans hax, hxc, hcy, hyb.trans hb, hFC, hLocalPSC, hCrit, hOff, hX, hY, hIX, hIY⟩

end

end Uniruledness.AbelianCover

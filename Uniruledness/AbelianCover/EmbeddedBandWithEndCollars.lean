import Uniruledness.AbelianCover.ContinuousBandWithEndCollars

/-! Embed a band in dimension at least five, keeping its end
collars and the homotopy class of the connecting strip. -/

namespace Uniruledness.AbelianCover

open Function Module Set Topology
open scoped ContDiff Manifold unitInterval

noncomputable section

/-- A closed strip in the unit band, parametrized by
its longitudinal interval and the transverse interval `[-1,1]`. -/
def bandRectangle (a b : ℝ) : Set BandPlane :=
  bandCoordinates ⁻¹' (Icc a b ×ˢ Icc (-1) 1)

theorem isCompact_bandRectangle (a b : ℝ) : IsCompact (bandRectangle a b) := by
  have hImage : bandRectangle a b = bandCoordinates.symm '' (Icc a b ×ˢ Icc (-1) 1) := by
    ext z
    constructor
    · intro hz
      exact ⟨bandCoordinates z, hz, bandCoordinates.symm_apply_apply z⟩
    · rintro ⟨v, hv, rfl⟩
      change bandCoordinates (bandCoordinates.symm v) ∈ Icc a b ×ˢ Icc (-1) 1
      rwa [bandCoordinates.apply_symm_apply]
  rw [hImage]
  exact (isCompact_Icc.prod isCompact_Icc).image bandCoordinates.symm.continuous

variable {F Y D M : Type}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ, D) ∞ Y] [SecondCountableTopology Y]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)

set_option maxHeartbeats 6500000 in
/-- A connector and two disjoint smooth collars determine a smooth
embedded band in the same relative homotopy class. The band avoids
the obstacle in its interior and keeps its middle strip in the
given open region. -/
theorem exists_immersed_embedded_band_with_tapered_end_collars
    (left right : C(BandPlane, M))
    (hLeft : ContMDiff (J BandPlane) (J F) ∞ left)
    (hRight : ContMDiff (J BandPlane) (J F) ∞ right)
    {x y : M} (p : Path x y)
    (hx : left (bandCoordinates.symm (1 / 3, 0)) = x)
    (hy : right (bandCoordinates.symm (2 / 3, 0)) = y)
    {k : Y → M} (hk : ContMDiff (J D) (J F) ∞ k)
    (hDim : 4 < finrank ℝ F) (hObsDim : 2 + finrank ℝ D < finrank ℝ F)
    {W : Set M} (hW : IsOpen W) (hp : ∀ s, p s ∈ W) :
    let K := bandRectangle 0 1
    let L := bandRectangle 0 (1 / 8)
    let R := bandRectangle (7 / 8) 1
    InjOn left L → InjOn right R → Disjoint (left '' L) (right '' R) →
    (∀ z ∈ L, Injective (mfderiv (J BandPlane) (J F) left z)) →
    (∀ z ∈ R, Injective (mfderiv (J BandPlane) (J F) right z)) →
    (∀ z ∈ L, 0 < (bandCoordinates z).1 → left z ∉ range k) →
    (∀ z ∈ R, (bandCoordinates z).1 < 1 → right z ∉ range k) →
    ∃ f : C(BandPlane, M), ∃ g : BandPlane → M, ∃ hg : ContMDiffOn (J BandPlane) (J F) ∞ g K,
      (∀ z, (bandCoordinates z).1 ∈ Icc (1 / 3) (2 / 3) →
        f z = p (projIcc 0 1 zero_le_one (3 * (bandCoordinates z).1 - 1))) ∧
      (∀ z, (bandCoordinates z).1 ≤ 1 / 3 → f z = left (bandInitialTaper z)) ∧
      (∀ z, 2 / 3 ≤ (bandCoordinates z).1 → f z = right (bandTerminalTaper z)) ∧
      IsClosedEmbedding (fun z : K => g z.val) ∧
      (∀ z ∈ K, Injective (mfderiv (J BandPlane) (J F) g z)) ∧
      EqOn g left L ∧ EqOn g right R ∧ MapsTo g (bandRectangle (1 / 3) (2 / 3)) W ∧
      (∀ z ∈ K, 0 < (bandCoordinates z).1 → (bandCoordinates z).1 < 1 → g z ∉ range k) ∧
      (f.comp (ContinuousMap.subtypeVal K)).HomotopicRel
        ⟨fun z => g z.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' (L ∪ R)) := by
  intro K L R hLInj hRInj hDisj hLImm hRImm hLAvoid hRAvoid
  obtain ⟨f, hfLeft, hfRight, hfM⟩ := exists_continuous_band_with_tapered_end_collars left right p hx hy
  let : Nonempty M := ⟨x⟩
  let O₁ := {z | (bandCoordinates z).1 < 1 / 6}
  let O₂ := {z | 5 / 6 < (bandCoordinates z).1}
  have hO₁ : IsOpen O₁ := isOpen_lt bandCoordinates.continuous.fst continuous_const
  have hO₂ : IsOpen O₂ := isOpen_lt continuous_const bandCoordinates.continuous.fst
  have hKL : L ⊆ K := fun _ hz => ⟨Icc_subset_Icc le_rfl (by norm_num) hz.1, hz.2⟩
  have hKR : R ⊆ K := fun _ hz => ⟨Icc_subset_Icc (by norm_num) le_rfl hz.1, hz.2⟩
  have hOL : L ⊆ O₁ := fun _ hz => hz.1.2.trans_lt (by norm_num : (1 : ℝ) / 8 < 1 / 6)
  have hOR : R ⊆ O₂ := fun _ hz => (by norm_num : (5 : ℝ) / 6 < 7 / 8).trans_le hz.1.1
  have hEqL : EqOn f left O₁ := by
    intro z hz
    have hz' : (bandCoordinates z).1 ≤ 1 / 6 := le_of_lt hz
    rw [hfLeft z (hz'.trans (by norm_num)), bandInitialTaper_eq_self z hz']
  have hEqR : EqOn f right O₂ := by
    intro z hz
    have hz' : 5 / 6 ≤ (bandCoordinates z).1 := le_of_lt hz
    rw [hfRight z ((by norm_num : (2 : ℝ) / 3 ≤ 5 / 6).trans hz'), bandTerminalTaper_eq_self z hz']
  have hSm : ContMDiffOn (J BandPlane) (J F) ∞ f (O₁ ∪ O₂) :=
    (hLeft.contMDiffOn.congr hEqL).union_of_isOpen (hRight.contMDiffOn.congr hEqR) hO₁ hO₂
  have hInj : InjOn f (L ∪ R) := by
    intro v hv w hw he
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact hLInj hv hw ((hEqL (hOL hv)).symm.trans (he.trans (hEqL (hOL hw))))
    · have he' : left v = right w := (hEqL (hOL hv)).symm.trans (he.trans (hEqR (hOR hw)))
      exact (Set.disjoint_left.mp hDisj ⟨v, hv, rfl⟩ ⟨w, hw, he'.symm⟩).elim
    · have he' : left w = right v := (hEqL (hOL hw)).symm.trans (he.symm.trans (hEqR (hOR hv)))
      exact (Set.disjoint_left.mp hDisj ⟨w, hw, rfl⟩ ⟨v, hv, he'.symm⟩).elim
    · exact hRInj hv hw ((hEqR (hOR hv)).symm.trans (he.trans (hEqR (hOR hw))))
  have hImm (z : BandPlane) (hz : z ∈ L ∪ R) :
      Injective (mfderiv (J BandPlane) (J F) f z) := by
    rcases hz with hz | hz
    · rw [(hEqL.eventuallyEq_of_mem (hO₁.mem_nhds (hOL hz))).mfderiv_eq]
      exact hLImm z hz
    · rw [(hEqR.eventuallyEq_of_mem (hO₂.mem_nhds (hOR hz))).mfderiv_eq]
      exact hRImm z hz
  have hD : finrank ℝ BandPlane = 2 := by simp [BandPlane]
  have hMark : bandRectangle (1 / 3) (2 / 3) ⊆ K :=
    fun _ hz => ⟨Icc_subset_Icc (by norm_num) (by norm_num) hz.1, hz.2⟩
  obtain ⟨g, hg, hEmb, hGImm, hAvoid, hMarkW, hHom⟩ :=
    exists_relative_immersed_embedding_into_compact_manifold_in_open_region f
      (isCompact_bandRectangle 0 1)
      ((isCompact_bandRectangle 0 (1 / 8)).isClosed.union (isCompact_bandRectangle (7 / 8) 1).isClosed)
      (union_subset hKL hKR) (hO₁.union hO₂) (union_subset_union hOL hOR) hSm hk
      (by rw [hD]; exact hDim) (by rwa [hD]) hInj hImm
      (isCompact_bandRectangle (1 / 3) (2 / 3)) hMark hW
      (fun z hz => (hfM z hz.1).symm ▸ hp _)
  obtain ⟨H⟩ := hHom
  have hFixed (z : BandPlane) (hz : z ∈ L ∪ R) : g z = f z :=
    (H.fst_eq_snd (show (⟨z, union_subset hKL hKR hz⟩ : K) ∈ Subtype.val ⁻¹' (L ∪ R) from hz)).symm
  have hGL : EqOn g left L := fun z hz => (hFixed z (Or.inl hz)).trans (hEqL (hOL hz))
  have hGR : EqOn g right R := fun z hz => (hFixed z (Or.inr hz)).trans (hEqR (hOR hz))
  refine ⟨f, g, hg, hfM, hfLeft, hfRight, hEmb, hGImm, hGL, hGR, hMarkW, ?_, ⟨H⟩⟩
  intro z hz hPos hLess
  by_cases h : z ∈ L ∪ R
  · rcases h with h | h
    · exact (hGL h).symm ▸ hLAvoid z h hPos
    · exact (hGR h).symm ▸ hRAvoid z h hLess
  · exact Set.disjoint_left.mp hAvoid ⟨z, ⟨hz, h⟩, rfl⟩

/-- A connector and two disjoint smooth collars determine a smooth
embedded band in the same relative homotopy class. The band avoids
the obstacle in its interior and keeps its middle strip in the
given open region. -/
theorem exists_immersed_embedded_band_with_end_collars
    (left right : C(BandPlane, M))
    (hLeft : ContMDiff (J BandPlane) (J F) ∞ left)
    (hRight : ContMDiff (J BandPlane) (J F) ∞ right)
    {x y : M} (p : Path x y)
    (hx : left (bandCoordinates.symm (1 / 3, 0)) = x)
    (hy : right (bandCoordinates.symm (2 / 3, 0)) = y)
    {k : Y → M} (hk : ContMDiff (J D) (J F) ∞ k)
    (hDim : 4 < finrank ℝ F) (hObsDim : 2 + finrank ℝ D < finrank ℝ F)
    {W : Set M} (hW : IsOpen W) (hp : ∀ s, p s ∈ W) :
    let K := bandRectangle 0 1
    let L := bandRectangle 0 (1 / 8)
    let R := bandRectangle (7 / 8) 1
    InjOn left L → InjOn right R → Disjoint (left '' L) (right '' R) →
    (∀ z ∈ L, Injective (mfderiv (J BandPlane) (J F) left z)) →
    (∀ z ∈ R, Injective (mfderiv (J BandPlane) (J F) right z)) →
    (∀ z ∈ L, 0 < (bandCoordinates z).1 → left z ∉ range k) →
    (∀ z ∈ R, (bandCoordinates z).1 < 1 → right z ∉ range k) →
    ∃ f : C(BandPlane, M), ∃ g : BandPlane → M, ∃ hg : ContMDiffOn (J BandPlane) (J F) ∞ g K,
      (∀ z, (bandCoordinates z).1 ∈ Icc (1 / 3) (2 / 3) →
        f z = p (projIcc 0 1 zero_le_one (3 * (bandCoordinates z).1 - 1))) ∧
      IsClosedEmbedding (fun z : K => g z.val) ∧
      (∀ z ∈ K, Injective (mfderiv (J BandPlane) (J F) g z)) ∧
      EqOn g left L ∧ EqOn g right R ∧ MapsTo g (bandRectangle (1 / 3) (2 / 3)) W ∧
      (∀ z ∈ K, 0 < (bandCoordinates z).1 → (bandCoordinates z).1 < 1 → g z ∉ range k) ∧
      (f.comp (ContinuousMap.subtypeVal K)).HomotopicRel
        ⟨fun z => g z.val, continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
        (Subtype.val ⁻¹' (L ∪ R)) := by
  intro K L R hLInj hRInj hDisj hLImm hRImm hLAvoid hRAvoid
  obtain ⟨f, g, hg, hfM, _, _, hEmb, hImm, hL, hR, hW', hAvoid, hHom⟩ :=
    exists_immersed_embedded_band_with_tapered_end_collars left right hLeft hRight p hx hy
      hk hDim hObsDim hW hp hLInj hRInj hDisj hLImm hRImm hLAvoid hRAvoid
  exact ⟨f, g, hg, hfM, hEmb, hImm, hL, hR, hW', hAvoid, hHom⟩

end

end Uniruledness.AbelianCover

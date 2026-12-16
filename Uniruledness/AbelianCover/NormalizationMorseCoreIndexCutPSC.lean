import Uniruledness.AbelianCover.NormalizationPuncturedMorseCoreTopology
import Uniruledness.AbelianCover.UpperIndexOrderedMorseBandPSC

/-! The index-ordered compact normalization Morse band
has a regular PSC cut above all low-index critical points. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold unitInterval Topology Topology.Homotopy

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev Zcorn := 𝓘(ℝ, Zmodel)

local instance normalizationMorseCoreIndexCutCharts : ChartedSpace Zmodel Z :=
  normalizationComplexAnalyticChartedSpace

local instance normalizationMorseCoreIndexCutIsManifold : IsManifold Zcorn ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 7500000 in
/-- The compact normalization-to-sphere band contains a
regular PSC section. All critical points between the
incoming normalization and this section have index at
most two. The full band retains the relative disk property. -/
theorem exists_normalization_punctured_morse_core_with_psc_index_cut
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a b c : ℝ) (hab : a < b),
      c ∈ Ioo a b ∧ ContMDiff J R ∞ f ∧ (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
      (∀ x, mfderiv J R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) f x) 0).det) ∧
      (∀ x, f x = c → mfderiv J R f x ≠ 0) ∧
      (∀ x, mfderiv J R f x = 0 → f x ∈ Icc a c →
        morseCriticalIndex («I» := Fin 7) f x < 3) ∧
      ∃ (L : HeightProductCollar J Zcorn (P := Z) f a)
        (D : RegularLevelAtlas («I» := Fin 7) (-f) (-c) 6),
      D.HasPositiveScalarCurvature ∧
      let K := f ⁻¹' Icc a b
      let i := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩
      SimplyConnectedSpace K ∧
      ∀ (u : C(I^(Fin 2), K)) (v : C(Cube.boundary (Fin 2), Z)),
        (∀ z : Cube.boundary (Fin 2), u z.val = i (v z)) →
        ∃ g : C(I^(Fin 2), Z), (∀ z : Cube.boundary (Fin 2), g z.val = v z) ∧
          u.HomotopicRel (i.comp g) (Cube.boundary (Fin 2)) := by
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
  let := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
  let : SecondCountableTopology (EuclideanHalfSpace (6 + 1)) := (𝓡∂ (6 + 1)).secondCountableTopology
  let : SecondCountableTopology C.carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace (6 + 1)) C.carrier
  let X := puncturedManifoldOpen p
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin (6 + 1) → ℝ) X
  let : SigmaCompactSpace X := inferInstance
  obtain ⟨f, a, b, hab, hf, hCompact, hFin, hInj, hMorse, hOrder, L, U, hCore⟩ :=
    exists_normalization_punctured_index_ordered_morse_core_with_fixedBoundary_disks C h₂ hCover p
  have hRa (x : X) (hx : f x = a) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf L.region L.interval L.identify L.height_eq
      ⟨x, L.covers_level x hx⟩
  obtain ⟨c, hc, D, hPSC, hRegC, hHigh⟩ := exists_psc_at_high_index_cut_below_round_end f hf hab
    (Fintype.card_fin 7) (by norm_num : 1 < 6) hCompact hFin hInj hRa hMorse hOrder U
  have hLow (x : X) (hx : mfderiv J R f x = 0) (hBand : f x ∈ Icc a c) :
      morseCriticalIndex («I» := Fin 7) f x < 3 := by
    apply lt_of_not_ge
    intro he
    exact hBand.2.not_gt ((hHigh x hx ⟨hBand.1, hBand.2.trans hc.2.le⟩).mpr he)
  exact ⟨f, a, b, c, hab, hc, hf, hCompact, hFin, hInj, hMorse, hRegC, hLow, L, D, hPSC, hCore⟩

end

end Uniruledness.AbelianCover

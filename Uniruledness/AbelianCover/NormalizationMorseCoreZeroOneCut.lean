import Uniruledness.AbelianCover.NormalizationPuncturedMorseCoreTopology
import Uniruledness.AbelianCover.OrderedMorseBandZeroOneCut

/-! Isolate the path connected zero- and one-handle part
of the punctured filling of the normalization. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold unitInterval Topology

noncomputable section

private abbrev A := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev Zcorn := 𝓘(ℝ, Zmodel)

local instance normalizationZeroOneCutCharts : ChartedSpace Zmodel Z :=
  normalizationComplexAnalyticChartedSpace

local instance normalizationZeroOneCutIsManifold : IsManifold Zcorn ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 9500000 in
/-- The punctured filling has a regular cut whose lower
band contains only the zero- and one-handles. Both the
open and closed versions of this band are path connected. -/
theorem exists_normalization_punctured_morse_core_with_connected_zero_one_cut
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier)) :
    letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C.carrier := C.charted
    letI : IsManifold (𝓡∂ (6 + 1)) ∞ C.carrier := C.smooth
    letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
    letI := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
    ∃ (f : puncturedManifoldOpen p → ℝ) (a c : ℝ), a < c ∧
      ContMDiff J R ∞ f ∧ (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
      {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
      (∀ x, mfderiv J R f x = 0 →
        IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction («I» := Fin 7) f x) 0).det) ∧
      (∀ x, f x = c → mfderiv J R f x ≠ 0) ∧
      (∀ x, mfderiv J R f x = 0 → f x ∈ Icc a c → morseCriticalIndex («I» := Fin 7) f x < 2) ∧
      PathConnectedSpace (f ⁻¹' Icc a c) ∧ IsPathConnected (f ⁻¹' Ioo a c) ∧
      Nonempty (HeightProductCollar J Zcorn (P := Z) f a) := by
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
  obtain ⟨f, a, b, hab, hf, hCompact, hFin, hInj, hMorse, hOrder, L, U, hCore, _⟩ :=
    exists_normalization_punctured_index_ordered_morse_core_with_fixedBoundary_disks C h₂ hCover p
  have hRa (x : X) (hx : f x = a) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf L.region L.interval L.identify L.height_eq
      ⟨x, L.covers_level x hx⟩
  have hRb (x : X) (hx : f x = b) : mfderiv J R f x ≠ 0 :=
    regularLevel_mfderiv_ne_zero_of_productCollar hf U.region U.interval U.identify U.height_eq
      ⟨x, U.covers_level x hx⟩
  let : SimplyConnectedSpace (f ⁻¹' Icc a b) := hCore
  let y : Z := normalizationExceptionalWallSphere OnePoint.infty
  let x := L.levelSectionInBand (l := a) (u := b) ⟨le_rfl, hab.le⟩ y
  have hNonempty : (f ⁻¹' {a}).Nonempty := ⟨x.val, L.height_eq (y, ⟨a, L.level_mem⟩)⟩
  obtain ⟨c, hc, hRc, hPath, hOpenPath, hCut⟩ :=
    exists_pathConnected_zero_one_cut_of_index_ordered_morse_band f hf hCompact hFin hInj hMorse
      hab hRa hRb hOrder hNonempty inferInstance
  refine ⟨f, a, c, hc.1, hf, hCompact, hFin, hInj, hMorse, hRc, ?_, hPath, hOpenPath, ⟨L⟩⟩
  intro z hz hzc
  have hzc' : f z < c := hzc.2.lt_of_ne (fun h => hRc z h hz)
  exact (hCut z hz ⟨hzc.1, hzc.2.trans hc.2.le⟩).1.mp hzc'

end

end Uniruledness.AbelianCover

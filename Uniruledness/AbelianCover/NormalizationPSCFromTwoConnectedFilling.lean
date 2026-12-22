import Uniruledness.AbelianCover.NormalizationWithoutIndexOneMarkedFamily
import Uniruledness.AbelianCover.NormalizationMarkedLevelOddSphere
import Uniruledness.AbelianCover.NonSpinCircleFamilyPSCDescent
import Uniruledness.AbelianCover.NormalizationMorsePresentationPSC

/-! An oriented two-connected filling of the actual normalization
supplies positive scalar curvature on its original smooth manifold. -/

namespace Uniruledness.AbelianCover

open Bundle Function Metric Module Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev Zcorn := 𝓘(ℝ, V)
private abbrev A := 𝓡∂ 7
private abbrev E₆ := EuclideanSpace ℝ (Fin 6)
private abbrev H := 𝓘(ℝ, E₆)
private abbrev L := 𝓘(ℝ, Fin 6 → ℝ)
private abbrev levCoordinates := (EuclideanSpace.equiv (Fin 6) ℝ).symm

local instance normalizationPSCFromFillingCharts : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace
local instance normalizationPSCFromFillingSmooth : IsManifold Zcorn ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B] [CompactSpace B]

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 950000 in
/-- For the original normalization boundary, an oriented filling
whose incoming inclusion surjects on second homotopy yields a
PSC metric in the real-coordinate model. -/
theorem normalization_exists_realModelPSC_of_twoConnected_filling
    (C : CollaredNormalizationSurgeryState B) (h₂ : Surjective C.incomingSecondHomotopy)
    (hCover : A.boundary C.carrier ⊆ range C.incoming)
    (p : manifoldInteriorOpen A (M := C.carrier))
    (hOrient : letI : ChartedSpace (EuclideanHalfSpace 7) C.carrier := C.charted
      PositiveJacobianAtlas A C.carrier) :
    letI := realLinearChartedSpace (M := Z) normalizationMorseRealBasis.symm
    letI := realLinearChartedSpace_isManifold (M := Z) (n := ∞) normalizationMorseRealBasis.symm
    ∃ G : ContMDiffRiemannianMetric L ∞ (Fin 6 → ℝ) (TangentSpace (M := Z) L),
      ∀ x : Z, positiveSmoothCoordinateMetricAt (riemannianPreferredChartMatrix G x) (chartAt (Fin 6 → ℝ) x x) := by
  let : ChartedSpace (EuclideanHalfSpace 7) C.carrier := C.charted
  let : IsManifold A ∞ C.carrier := C.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C.carrier)
  let := halfSpaceInteriorReal_isManifold (d := 6) (W := C.carrier)
  obtain ⟨f, g, a, b, t, c, c', A₀, D, k, _, _, _, hf, hg, _, _, ⟨C₀⟩, _, hDPSC, hSCY, hFamily, _⟩ :=
    exists_normalization_marked_family_without_indexOne_handles C h₂ hCover p hOrient
  let X := {x // f x = a}
  let Y := {x // g x = c'}
  have hCompX : IsCompact {x | f x = a} :=
    (hf.compactBand a a).of_isClosed_subset (isClosed_eq hf.smooth.continuous continuous_const)
      (fun _ hx => ⟨hx.ge, hx.le⟩)
  have hCompY : IsCompact {x | g x = c'} :=
    (hg.compactBand c' c').of_isClosed_subset (isClosed_eq hg.smooth.continuous continuous_const)
      (fun _ hx => ⟨hx.ge, hx.le⟩)
  let : CompactSpace X := isCompact_iff_compactSpace.mp hCompX
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hCompY
  let := A₀.chartedSpace
  let := A₀.isManifold
  let := D.chartedSpace
  let := D.isManifold
  let EX := diffeomorphToRealLinearChartedSpace (M := X) (n := ∞) levCoordinates
  let EY := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) levCoordinates
  let := realLinearChartedSpace (M := X) levCoordinates
  let := realLinearChartedSpace (M := Y) levCoordinates
  let := realLinearChartedSpace_isManifold (M := X) (n := ∞) levCoordinates
  let := realLinearChartedSpace_isManifold (M := Y) (n := ∞) levCoordinates
  obtain ⟨hSCX, hOdd⟩ := normalization_marked_level_has_unframed_tangent_sphere C₀ A₀ hCompX
  let : SimplyConnectedSpace X := hSCX
  let : SimplyConnectedSpace Y := hSCY
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E₆ X
  obtain ⟨T, a', b', ha', hab', hRad, hDisj, ρ, hρ, hRadius, hBelow, hOff, ⟨S⟩⟩ := hFamily
  let I := NormalizationTangentFrameIndex
  have hDim : finrank ℝ E₆ = Fintype.card I := by
    rw [finrank_euclideanSpace_fin]
    simp [I, NormalizationTangentFrameIndex]
  have hI : 3 ≤ Fintype.card I := by simp [I, NormalizationTangentFrameIndex]
  let u : sphere (0 : EuclideanSpace ℝ I) 1 :=
    ⟨EuclideanSpace.single (Sum.inl (0, 0)) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hY := D.euclidean_mark_psc hDPSC EY.symm
  have hX := S.psc_descent_of_unframed_tangent_sphere_family (Nat.card (Fin (k + 1))) rfl
    hOdd hDim hI u T hDisj ha' hab' hRad ρ hρ hRadius hBelow hOff hY
  have hA₀ := A₀.psc_of_euclidean_mark hX EX.symm
  let D₀ := C₀.centralLevelDiffeomorph A₀
  let DZ := diffeomorphToRealLinearChartedSpace (M := Z) (n := ∞) normalizationMorseRealBasis.symm
  let := realLinearChartedSpace (M := Z) normalizationMorseRealBasis.symm
  let := realLinearChartedSpace_isManifold (M := Z) (n := ∞) normalizationMorseRealBasis.symm
  let T₀ := DZ.symm.trans D₀
  obtain ⟨G, hG⟩ := hA₀
  exact ⟨diffeomorphPullbackRiemannianMetric T₀ G,
    fun x => diffeomorphPullbackRiemannianMetric_positive T₀ G x (hG (T₀ x))⟩

end

end Uniruledness.AbelianCover

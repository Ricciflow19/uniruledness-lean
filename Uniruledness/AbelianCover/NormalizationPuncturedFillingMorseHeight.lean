import Uniruledness.AbelianCover.NormalizationTwoConnectedBordism
import Uniruledness.AbelianCover.PuncturedFillingMorseHeight

/-! Normalize a compact filling by interior surgeries, then
obtain a Morse height from its incoming marking to a round sphere. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev I := 𝓘(ℝ, Zmodel)
private abbrev A := 𝓡∂ 7
private abbrev J := 𝓘(ℝ, Fin 7 → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev S := sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

local instance normalizationPuncturedFillingCharts : ChartedSpace Zmodel Z :=
  normalizationComplexAnalyticChartedSpace

local instance normalizationPuncturedFillingIsManifold : IsManifold I ω Z :=
  normalizationComplexPoints_isRealManifold

variable {B : Type} [TopologicalSpace B]

/-- The incoming marking is the zero section of its original
smooth collar. -/
def CollaredNormalizationManifold.smoothIncomingCollar (C : CollaredNormalizationManifold B) :
    SmoothMarkedBoundaryCollar I A Z C.carrier :=
  ⟨C.incomingRegion, C.incomingInterval, C.incomingZero, C.incomingCollar⟩

@[simp]
theorem CollaredNormalizationManifold.smoothIncomingCollar_zeroSection
    (C : CollaredNormalizationManifold B) :
    C.smoothIncomingCollar.zeroSection = C.incoming := rfl

/-- The incoming collar contains points in the interior of
the compact filling. -/
theorem CollaredNormalizationManifold.interior_nonempty (C : CollaredNormalizationManifold B) :
    Nonempty (manifoldInteriorOpen A (M := C.carrier)) := by
  obtain ⟨s, hs, hS⟩ := exists_halfSpaceCollar_closed_radius C.incomingInterval C.incomingZero
  let u : EuclideanHalfSpace 1 := ⟨EuclideanSpace.single 0 s, by simpa using hs.le⟩
  have hu : u.val 0 = s := by simp [u]
  let q : Z × C.incomingInterval :=
    (normalizationExceptionalWallSphere OnePoint.infty, ⟨u, hS u hu.le⟩)
  exact ⟨⟨(C.incomingCollar q).val, (smoothHalfSpaceCollar_mem_interior_iff C.incomingCollar q).mpr
    (show 0 < u.val 0 by rwa [hu])⟩⟩

/-- The interior surgeries produce a two-connected oriented filling
with the same entire marked boundary and a point available for puncturing. -/
theorem exists_oriented_normalization_twoConnected_filling
    [CompactSpace B] (C : CollaredNormalizationCircleState B)
    (hOrient : PositiveJacobianAtlas A C.carrier)
    (hCover : A.boundary C.carrier ⊆ range C.toCollaredNormalizationManifold.incoming) :
    ∃ C' : CollaredNormalizationSurgeryState B, Surjective C'.incomingSecondHomotopy ∧
      PositiveJacobianAtlas A C'.carrier ∧ (A.boundary C'.carrier ⊆ range C'.incoming) ∧
      Nonempty (manifoldInteriorOpen A (M := C'.carrier)) := by
  obtain ⟨_, _, C', _, _, hSurj, hPos, hBoundary⟩ :=
    exists_oriented_normalization_twoConnected_bordism_by_interior_surgeries C hOrient
  let := C.toCollaredNormalizationManifold.boundaryCharts
  let := C'.boundaryCharts
  obtain ⟨D, hD⟩ := hBoundary
  have hCover' : A.boundary C'.carrier ⊆ range C'.incoming := by
    intro y hy
    let y' : A.boundary C'.carrier := ⟨y, hy⟩
    let x : A.boundary C.carrier := D.symm y'
    obtain ⟨z, hz⟩ := hCover x.property
    have he : C.toCollaredNormalizationManifold.incomingBoundary z = x := Subtype.ext hz
    have he' := hD z
    rw [he, D.apply_symm_apply] at he'
    exact ⟨z, congrArg Subtype.val he'.symm⟩
  exact ⟨C', hSurj, hPos, hCover', C'.toCollaredNormalizationManifold.interior_nonempty⟩

set_option maxHeartbeats 7000000 in
/-- Starting with a compact oriented collared filling whose
entire boundary is its incoming normalization, interior
surgeries make it simply connected with surjective incoming
second homotopy. The punctured interior then has a proper
Morse height with normalization and round sphere level collars. -/
theorem exists_normalization_twoConnected_filling_punctured_morse_height
    [CompactSpace B] (C : CollaredNormalizationCircleState B)
    (hOrient : PositiveJacobianAtlas A C.carrier)
    (hCover : A.boundary C.carrier ⊆ range C.toCollaredNormalizationManifold.incoming) :
    ∃ C' : CollaredNormalizationSurgeryState B, Surjective C'.incomingSecondHomotopy ∧
      (A.boundary C'.carrier ⊆ range C'.incoming) ∧
      letI : ChartedSpace (EuclideanHalfSpace (6 + 1)) C'.carrier := C'.charted
      letI : IsManifold (𝓡∂ (6 + 1)) ∞ C'.carrier := C'.smooth
      letI := halfSpaceInteriorRealChartedSpace (d := 6) (W := C'.carrier)
      ∃ (p : manifoldInteriorOpen A (M := C'.carrier))
        (f : puncturedManifoldOpen p → ℝ) (a b : ℝ), ContMDiff J R ∞ f ∧ a < b ∧
        (∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u)) ∧
        Nonempty (HeightProductCollar J I (P := Z) f a) ∧
        Nonempty (HeightProductCollar J (𝓡 6) (P := S) f b) ∧
        {x | mfderiv J R f x = 0}.Finite ∧ InjOn f {x | mfderiv J R f x = 0} ∧
        ∀ x, mfderiv J R f x = 0 →
          IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := Fin 7) f x) 0).det := by
  obtain ⟨C', hSurj, _, hCover', ⟨p⟩⟩ := exists_oriented_normalization_twoConnected_filling C hOrient hCover
  let : ChartedSpace (EuclideanHalfSpace (6 + 1)) C'.carrier := C'.charted
  let : IsManifold (𝓡∂ (6 + 1)) ∞ C'.carrier := C'.smooth
  let := halfSpaceInteriorRealChartedSpace (d := 6) (W := C'.carrier)
  let A' := C'.toCollaredNormalizationManifold.smoothIncomingCollar
  have hA' : A.boundary C'.carrier ⊆ range A'.zeroSection := hCover'
  obtain ⟨f, a, b, hf⟩ := exists_morse_height_of_punctured_smooth_filling (d := 6) A' hA' p
  exact ⟨C', hSurj, hCover', p, f, a, b, hf⟩

end

end Uniruledness.AbelianCover

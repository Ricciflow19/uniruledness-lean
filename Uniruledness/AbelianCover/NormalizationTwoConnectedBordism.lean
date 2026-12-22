import Uniruledness.AbelianCover.NormalizationFiniteCircleSurgery

/-! A compact connected oriented collared normalization manifold
can be replaced by one whose incoming inclusion is two-connected,
using only surgeries in the interior. -/

namespace Uniruledness.AbelianCover

open Function TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Model := 𝓡∂ 7
private abbrev Z := normalizationComplexPoints

variable {B : Type} [TopologicalSpace B]

/-- The simply connected circle-surgery output is the input data
for the two-sphere surgeries. -/
def CollaredNormalizationCircleState.asSphereSurgeryState
    (C : CollaredNormalizationCircleState B) (h : SimplyConnectedSpace C.carrier) :
    CollaredNormalizationSurgeryState B where
  toCollaredNormalizationManifold := C.toCollaredNormalizationManifold
  simplyConnected := h

set_option maxHeartbeats 4500000 in
/-- First perform interior circle surgeries to make the manifold
simply connected, then interior two-sphere surgeries to make the
incoming normalization surject on second homotopy. The original
smooth boundary and its incoming parametrization are identified. -/
theorem exists_oriented_normalization_twoConnected_bordism_by_interior_surgeries
    [CompactSpace B] (C : CollaredNormalizationCircleState B)
    (hOrient : PositiveJacobianAtlas Model C.carrier) :
    ∃ (C₁ : CollaredNormalizationCircleState B) (hSC : SimplyConnectedSpace C₁.carrier)
      (C₂ : CollaredNormalizationSurgeryState B),
      NormalizationCircleSurgerySequence C C₁ ∧
      Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T))
        (C₁.asSphereSurgeryState hSC) C₂ ∧
      Surjective C₂.incomingSecondHomotopy ∧ PositiveJacobianAtlas Model C₂.carrier ∧
      letI := C.toCollaredNormalizationManifold.boundaryCharts
      letI := C₂.boundaryCharts
      ∃ D : Model.boundary C.carrier ≃ₘ^∞⟮𝓘(ℝ, Fin 6 → ℝ), 𝓘(ℝ, Fin 6 → ℝ)⟯
          Model.boundary C₂.carrier,
        ∀ z : Z, D (C.toCollaredNormalizationManifold.incomingBoundary z) = C₂.incomingBoundary z := by
  obtain ⟨C₁, hCircle, hSC, hC₁⟩ := exists_oriented_normalization_circle_surgery_sequence_simplyConnected C hOrient
  let C₁' := C₁.asSphereSurgeryState hSC
  obtain ⟨C₂, hSphere, hSurj, hPos⟩ :=
    exists_normalization_collared_surgery_sequence_surjective_secondHomotopy_preserving_orientation C₁'
  refine ⟨C₁, hSC, C₂, hCircle, hSphere, hSurj, hPos hC₁, ?_⟩
  letI := C.toCollaredNormalizationManifold.boundaryCharts
  letI := C₁.toCollaredNormalizationManifold.boundaryCharts
  letI := C₂.boundaryCharts
  obtain ⟨D, hD⟩ := normalization_circle_surgery_sequence_boundary_diffeomorph hCircle
  obtain ⟨E, hE⟩ := normalization_interior_surgery_sequence_boundary_diffeomorph hSphere
  refine ⟨D.trans E, ?_⟩
  intro z
  change E (D (C.toCollaredNormalizationManifold.incomingBoundary z)) = C₂.incomingBoundary z
  rw [hD]
  exact hE z

/-- The two-connected normalization bordism produced by interior
surgeries has the original marked smooth boundary. -/
theorem exists_normalization_twoConnected_bordism_by_interior_surgeries
    [CompactSpace B] (C : CollaredNormalizationCircleState B)
    (hOrient : PositiveJacobianAtlas Model C.carrier) :
    ∃ (C₁ : CollaredNormalizationCircleState B) (hSC : SimplyConnectedSpace C₁.carrier)
      (C₂ : CollaredNormalizationSurgeryState B),
      NormalizationCircleSurgerySequence C C₁ ∧
      Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T))
        (C₁.asSphereSurgeryState hSC) C₂ ∧
      Surjective C₂.incomingSecondHomotopy ∧
      letI := C.toCollaredNormalizationManifold.boundaryCharts
      letI := C₂.boundaryCharts
      ∃ D : Model.boundary C.carrier ≃ₘ^∞⟮𝓘(ℝ, Fin 6 → ℝ), 𝓘(ℝ, Fin 6 → ℝ)⟯
          Model.boundary C₂.carrier,
        ∀ z : Z, D (C.toCollaredNormalizationManifold.incomingBoundary z) = C₂.incomingBoundary z := by
  obtain ⟨C₁, hSC, C₂, hCircle, hSphere, hSurj, _, hBoundary⟩ :=
    exists_oriented_normalization_twoConnected_bordism_by_interior_surgeries C hOrient
  exact ⟨C₁, hSC, C₂, hCircle, hSphere, hSurj, hBoundary⟩

end

end Uniruledness.AbelianCover

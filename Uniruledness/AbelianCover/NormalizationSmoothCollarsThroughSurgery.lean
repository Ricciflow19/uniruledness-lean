import Uniruledness.AbelianCover.NormalizationTwoConnectedBordism
import Uniruledness.AbelianCover.SmoothBoundaryCollarPair

/-! Both marked smooth boundary collars survive the interior
circle and relative two-sphere surgeries on the normalization
bordism. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Model := 𝓡∂ 7

variable {B E E' H H' P Q : Type} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace Q] [ChartedSpace H' Q]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  [BoundarylessManifold I P] [BoundarylessManifold I' Q] [CompactSpace P] [CompactSpace Q]

/-- The circle surgery keeps both smooth marked collars, with
the two markings transported by the smooth boundary map. -/
theorem NormalizationInteriorCircleSurgery.exists_transfer_smooth_boundary_collars
    {C C' : CollaredNormalizationCircleState B} (D : NormalizationInteriorCircleSurgery C C')
    (A : SmoothBoundaryCollarPair I I' Model P Q C.carrier) :
    letI := C.toCollaredNormalizationManifold.boundaryCharts
    letI := C'.toCollaredNormalizationManifold.boundaryCharts
    ∃ A' : SmoothBoundaryCollarPair I I' Model P Q C'.carrier,
      (∀ p, A'.lower.zeroBoundary p = D.boundary (A.lower.zeroBoundary p)) ∧
      ∀ q, A'.upper.zeroBoundary q = D.boundary (A.upper.zeroBoundary q) := by
  letI := C.toCollaredNormalizationManifold.boundaryCharts
  letI := C'.toCollaredNormalizationManifold.boundaryCharts
  have hInj : Injective D.newInclusion :=
    D.identify.injective.comp (openOverlapGlueInl_isOpenEmbedding D.overlap).injective
  exact A.exists_transfer_along_boundary_equiv D.retained D.newInclusion D.retained_smooth hInj
    D.boundary.toEquiv D.boundary_eq

/-- The relative two-sphere surgery keeps both marked collars
through the smooth inclusion of its retained part. -/
theorem NormalizationInteriorTwoSphereSurgery.exists_transfer_smooth_boundary_collars
    {C C' : CollaredNormalizationSurgeryState B} (D : NormalizationInteriorTwoSphereSurgery C C')
    (A : SmoothBoundaryCollarPair I I' Model P Q C.carrier) :
    letI := C.boundaryCharts
    letI := C'.boundaryCharts
    ∃ A' : SmoothBoundaryCollarPair I I' Model P Q C'.carrier,
      (∀ p, A'.lower.zeroBoundary p = D.boundary (A.lower.zeroBoundary p)) ∧
      ∀ q, A'.upper.zeroBoundary q = D.boundary (A.upper.zeroBoundary q) := by
  letI := C.boundaryCharts
  letI := C'.boundaryCharts
  let U : Opens C.carrier := ⟨{x | D.a < D.radial x}, isOpen_lt continuous_const D.radial_continuous⟩
  let j (x : U) := D.identify (openOverlapGlueInl D.overlap x)
  have hInj : Injective j :=
    D.identify.injective.comp (openOverlapGlueInl_isOpenEmbedding D.overlap).injective
  exact A.exists_transfer_along_boundary_equiv U j D.retained_smooth hInj D.boundary.toEquiv D.boundary_eq

/-- Carry both smooth collars through any finite circle-surgery
sequence. The composed boundary identification respects both
parametrizations. -/
theorem normalization_circle_surgery_sequence_transfers_smooth_boundary_collars
    {C C' : CollaredNormalizationCircleState B} (h : NormalizationCircleSurgerySequence C C')
    (A : SmoothBoundaryCollarPair I I' Model P Q C.carrier) :
    ∃ (B' : Model.boundary C.carrier ≃ Model.boundary C'.carrier)
      (A' : SmoothBoundaryCollarPair I I' Model P Q C'.carrier),
      (∀ p, A'.lower.zeroBoundary p = B' (A.lower.zeroBoundary p)) ∧
      ∀ q, A'.upper.zeroBoundary q = B' (A.upper.zeroBoundary q) := by
  induction h with
  | refl => exact ⟨Equiv.refl _, A, fun _ => rfl, fun _ => rfl⟩
  | @tail S T _ hLast ih =>
    letI := S.toCollaredNormalizationManifold.boundaryCharts
    letI := T.toCollaredNormalizationManifold.boundaryCharts
    obtain ⟨B', A', hLower, hUpper⟩ := ih
    obtain ⟨D⟩ := hLast
    obtain ⟨A'', hLower', hUpper'⟩ := D.exists_transfer_smooth_boundary_collars A'
    exact ⟨B'.trans D.boundary.toEquiv, A'',
      fun p => (hLower' p).trans (congrArg D.boundary (hLower p)),
      fun q => (hUpper' q).trans (congrArg D.boundary (hUpper q))⟩

/-- Carry both smooth collars through any finite two-sphere
surgery sequence. The composed boundary identification respects
both parametrizations. -/
theorem normalization_two_sphere_surgery_sequence_transfers_smooth_boundary_collars
    {C C' : CollaredNormalizationSurgeryState B}
    (h : Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T)) C C')
    (A : SmoothBoundaryCollarPair I I' Model P Q C.carrier) :
    ∃ (B' : Model.boundary C.carrier ≃ Model.boundary C'.carrier)
      (A' : SmoothBoundaryCollarPair I I' Model P Q C'.carrier),
      (∀ p, A'.lower.zeroBoundary p = B' (A.lower.zeroBoundary p)) ∧
      ∀ q, A'.upper.zeroBoundary q = B' (A.upper.zeroBoundary q) := by
  induction h with
  | refl => exact ⟨Equiv.refl _, A, fun _ => rfl, fun _ => rfl⟩
  | @tail S T _ hLast ih =>
    letI := S.boundaryCharts
    letI := T.boundaryCharts
    obtain ⟨B', A', hLower, hUpper⟩ := ih
    obtain ⟨D⟩ := hLast
    obtain ⟨A'', hLower', hUpper'⟩ := D.exists_transfer_smooth_boundary_collars A'
    exact ⟨B'.trans D.boundary.toEquiv, A'',
      fun p => (hLower' p).trans (congrArg D.boundary (hLower p)),
      fun q => (hUpper' q).trans (congrArg D.boundary (hUpper q))⟩

/-- Surgery makes the incoming normalization two-connected while
preserving both smooth marked collars. -/
theorem exists_normalization_twoConnected_bordism_with_smooth_boundary_collars [CompactSpace B]
    (C : CollaredNormalizationCircleState B) (hOrient : PositiveJacobianAtlas Model C.carrier)
    (A : SmoothBoundaryCollarPair I I' Model P Q C.carrier) :
    ∃ (C₁ : CollaredNormalizationCircleState B) (hSC : SimplyConnectedSpace C₁.carrier)
      (C₂ : CollaredNormalizationSurgeryState B),
      NormalizationCircleSurgerySequence C C₁ ∧
      Relation.ReflTransGen (fun S T => Nonempty (NormalizationInteriorTwoSphereSurgery S T))
        (C₁.asSphereSurgeryState hSC) C₂ ∧ Surjective C₂.incomingSecondHomotopy ∧
      ∃ (B' : Model.boundary C.carrier ≃ Model.boundary C₂.carrier)
        (A' : SmoothBoundaryCollarPair I I' Model P Q C₂.carrier),
        (∀ p, A'.lower.zeroBoundary p = B' (A.lower.zeroBoundary p)) ∧
        ∀ q, A'.upper.zeroBoundary q = B' (A.upper.zeroBoundary q) := by
  obtain ⟨C₁, hSC, C₂, hCircle, hSphere, hSurj, _⟩ :=
    exists_normalization_twoConnected_bordism_by_interior_surgeries C hOrient
  obtain ⟨B₁, A₁, hL₁, hU₁⟩ := normalization_circle_surgery_sequence_transfers_smooth_boundary_collars hCircle A
  obtain ⟨B₂, A₂, hL₂, hU₂⟩ := normalization_two_sphere_surgery_sequence_transfers_smooth_boundary_collars hSphere A₁
  exact ⟨C₁, hSC, C₂, hCircle, hSphere, hSurj, B₁.trans B₂, A₂,
    fun p => (hL₂ p).trans (congrArg B₂ (hL₁ p)),
    fun q => (hU₂ q).trans (congrArg B₂ (hU₁ q))⟩

end

end Uniruledness.AbelianCover

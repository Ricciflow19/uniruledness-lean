import Uniruledness.AbelianCover.CoordinateCollarSliceChange
import Uniruledness.AbelianCover.CoordinateGeodesicFamilyNaturality
import Uniruledness.AbelianCover.CoordinateSurgeryCollarGlue

/-! Coordinate compatibility of the actual slices and the glued surgery collar. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped Topology

noncomputable section

private abbrev V (I : Type*) := I → ℝ
private abbrev Collar (I : Type*) := V (PUnit.{1} ⊕ I)

variable {A B I J : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq B] in
/-- Changing the ambient metric and coordinates together gives the same
induced metric on a slice, expressed in its new slice coordinates. -/
theorem coordinateGeodesicSlicePullbackMetric_change_coordinates
    (g : V A → Matrix A A ℝ) (h : V B → Matrix B B ℝ)
    (Ψ : ℝ × V I → V A × V A) (Φ : ℝ × V J → V B × V B)
    (f : V A → V B) (u : V I → V J) (r : ℝ) (q : V I)
    (hΨ : DifferentiableAt ℝ Ψ (r, q)) (hΦ : DifferentiableAt ℝ Φ (r, u q))
    (hf : DifferentiableAt ℝ f (Ψ (r, q)).1) (hu : DifferentiableAt ℝ u q)
    (hMetric : g (Ψ (r, q)).1 = coordinateMetricPullback h f (Ψ (r, q)).1)
    (hEq : (fun z => f (Ψ (r, z)).1) =ᶠ[𝓝 q] fun z => (Φ (r, u z)).1) :
    coordinateGeodesicSlicePullbackMetric g Ψ r q =
      coordinateMetricPullback (coordinateGeodesicSlicePullbackMetric h Φ r) u q := by
  let F (z : V I) := (Ψ (r, z)).1
  let H (z : V J) := (Φ (r, z)).1
  have hF : DifferentiableAt ℝ F q :=
    hΨ.fst.comp q ((differentiableAt_const r).prodMk differentiableAt_id)
  have hH : DifferentiableAt ℝ H (u q) :=
    hΦ.fst.comp (u q) ((differentiableAt_const r).prodMk differentiableAt_id)
  have hSlice : coordinateGeodesicSlicePullbackMetric h Φ r (u q) = coordinateMetricPullback h H (u q) :=
    coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback h Φ r (u q) hΦ
  calc
    coordinateGeodesicSlicePullbackMetric g Ψ r q = coordinateMetricPullback g F q :=
      coordinateGeodesicSlicePullbackMetric_eq_coordinateMetricPullback g Ψ r q hΨ
    _ = coordinateMetricPullback (coordinateMetricPullback h f) F q := by
      unfold coordinateMetricPullback
      change _ * g (F q) * _ = _ * coordinateMetricPullback h f (F q) * _
      rw [hMetric]
    _ = coordinateMetricPullback h (f ∘ F) q := (coordinateMetricPullback_comp h f F q hf hF).symm
    _ = coordinateMetricPullback h (H ∘ u) q := by
      change f ∘ F =ᶠ[𝓝 q] H ∘ u at hEq
      simp only [coordinateMetricPullback, coordinateJacobianMatrix, hEq.fderiv_eq, hEq.self_of_nhds]
    _ = coordinateMetricPullback (coordinateMetricPullback h H) u q :=
      coordinateMetricPullback_comp h H u q hH hu
    _ = coordinateMetricPullback (coordinateGeodesicSlicePullbackMetric h Φ r) u q := by
      unfold coordinateMetricPullback
      change _ * coordinateMetricPullback h H (u q) * _ = _ * coordinateGeodesicSlicePullbackMetric h Φ r (u q) * _
      rw [hSlice]

omit [DecidableEq J] in
/-- Two glued surgery collars agree on a slice-coordinate overlap when the
slice metrics and product metric agree there and the profiles are shared. -/
theorem coordinateSurgeryCollarMetric_pullback
    (G : ℝ → V J → Matrix J J ℝ) (P : V J → Matrix J J ℝ)
    (G' : ℝ → V I → Matrix I I ℝ) (P' : V I → Matrix I I ℝ)
    (u : V I → V J) (s ρ : ℝ) (q : V I) (r τ : ℝ → ℝ)
    (hu : DifferentiableAt ℝ u q)
    (hB : coordinateMetricPullback (G (r s)) u q = G' (r s) q)
    (hC : coordinateMetricPullback (G ρ) u q = G' ρ q)
    (hP : coordinateMetricPullback P u q = P' q) :
    coordinateMetricPullback (coordinateSurgeryCollarMetric G P ρ r τ) (coordinateCollarSliceMap u)
      (collarCoordinatePoint s q) = coordinateSurgeryCollarMetric G' P' ρ r τ (collarCoordinatePoint s q) := by
  let z := collarCoordinatePoint s q
  have hu' : DifferentiableAt ℝ u (collarCoordinateComponents z).2 := hu
  have hMap : coordinateCollarSliceMap u z = collarCoordinatePoint s (u q) := rfl
  change coordinateMetricPullback (coordinateSurgeryCollarMetric G P ρ r τ) (coordinateCollarSliceMap u) z =
    coordinateSurgeryCollarMetric G' P' ρ r τ z
  by_cases hs : ρ / 2 < s
  · have h₁ : coordinateSurgeryCollarMetric G P ρ r τ (coordinateCollarSliceMap u z) =
        collarCoordinateMetric (fun t => G (r t)) (coordinateCollarSliceMap u z) := by
      rw [hMap]
      exact if_pos hs
    have h₂ : coordinateSurgeryCollarMetric G' P' ρ r τ z = collarCoordinateMetric (fun t => G' (r t)) z :=
      if_pos hs
    unfold coordinateMetricPullback
    rw [h₁, h₂]
    change coordinateMetricPullback (collarCoordinateMetric (fun t => G (r t))) (coordinateCollarSliceMap u) z = _
    rw [coordinateMetricPullback_collarSliceMap _ _ _ hu']
    simp only [z, collarCoordinateMetric, collarCoordinateComponents_point, hB]
  · have h₁ : coordinateSurgeryCollarMetric G P ρ r τ (coordinateCollarSliceMap u z) =
        collarCoordinateMetric (fun t x => (1 - τ (-t)) • G ρ x + τ (-t) • P x) (coordinateCollarSliceMap u z) := by
      rw [hMap]
      exact if_neg hs
    have h₂ : coordinateSurgeryCollarMetric G' P' ρ r τ z =
        collarCoordinateMetric (fun t x => (1 - τ (-t)) • G' ρ x + τ (-t) • P' x) z := if_neg hs
    unfold coordinateMetricPullback
    rw [h₁, h₂]
    change coordinateMetricPullback (collarCoordinateMetric (fun t x => (1 - τ (-t)) • G ρ x + τ (-t) • P x))
      (coordinateCollarSliceMap u) z = _
    rw [coordinateMetricPullback_collarSliceMap _ _ _ hu']
    simp only [z, collarCoordinateMetric, collarCoordinateComponents_point,
      coordinateMetricPullback_smul_add, hC, hP]

end

end Uniruledness.AbelianCover

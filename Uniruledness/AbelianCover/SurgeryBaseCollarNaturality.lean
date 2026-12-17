import Uniruledness.AbelianCover.SurgeryBaseCollarGlue
import Uniruledness.AbelianCover.CoordinateCollarSliceChange

/-! Slice transitions preserve the PSC collar after the base deformation. -/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev CollarIndices (I : Type*) := PUnit.{1} ⊕ I
private abbrev V (I : Type*) := I → ℝ
private abbrev Mat (I : Type*) := Matrix I I ℝ
private abbrev MetricField (I : Type*) := V I → Mat I

set_option maxHeartbeats 1500000 in
omit [DecidableEq J] in
/-- Slice changes fix the radial cut. Thus the two spliced metrics agree
if the original collars and the base-deformation families agree. -/
theorem coordinateSurgeryCollarWithBase_pullback
    (H : MetricField (CollarIndices J)) (H' : MetricField (CollarIndices I))
    (B : ℝ → MetricField J) (B' : ℝ → MetricField I)
    (u : V I → V J) (s T₀ : ℝ) (q : V I) (hu : DifferentiableAt ℝ u q)
    (hH : coordinateMetricPullback H (coordinateCollarSliceMap u) (collarCoordinatePoint s q) =
      H' (collarCoordinatePoint s q))
    (hB : coordinateMetricPullback (B (-s + (-T₀ - 2))) u q = B' (-s + (-T₀ - 2)) q) :
    coordinateMetricPullback (coordinateSurgeryCollarWithBase H B T₀) (coordinateCollarSliceMap u)
      (collarCoordinatePoint s q) = coordinateSurgeryCollarWithBase H' B' T₀ (collarCoordinatePoint s q) := by
  classical
  let z := collarCoordinatePoint s q
  let F := coordinateCollarSliceMap u
  let D := coordinateJacobianMatrix F z
  let c := (-T₀ - 2) + 1
  let A := collarCoordinateMetric (fun t => B (-t + (-T₀ - 2)))
  let A' := collarCoordinateMetric (fun t => B' (-t + (-T₀ - 2)))
  have hS : (collarCoordinateComponents (F z)).1 = s := rfl
  have hS' : (collarCoordinateComponents z).1 = s := rfl
  have hB' : coordinateMetricPullback A F z = A' z := by
    rw [coordinateMetricPullback_collarSliceMap _ _ _ hu]
    simp only [A', z, collarCoordinateMetric, collarCoordinateComponents_point, hB]
  change Dᵀ * (coordinateCollarGlueAtRadius H A c (F z)) * D = coordinateCollarGlueAtRadius H' A' c z
  by_cases hs : c < s
  · have h₁ : coordinateCollarGlueAtRadius H A c (F z) = H (F z) :=
      ite_eq_left (show c < (collarCoordinateComponents (F z)).1 by rwa [hS])
    have h₂ : coordinateCollarGlueAtRadius H' A' c z = H' z :=
      ite_eq_left (show c < (collarCoordinateComponents z).1 by rwa [hS'])
    rw [h₁, h₂]
    exact hH
  · have h₁ : coordinateCollarGlueAtRadius H A c (F z) = A (F z) :=
      ite_eq_right (show ¬c < (collarCoordinateComponents (F z)).1 by rwa [hS])
    have h₂ : coordinateCollarGlueAtRadius H' A' c z = A' z :=
      ite_eq_right (show ¬c < (collarCoordinateComponents z).1 by rwa [hS'])
    rw [h₁, h₂]
    exact hB'

end

end Uniruledness.AbelianCover

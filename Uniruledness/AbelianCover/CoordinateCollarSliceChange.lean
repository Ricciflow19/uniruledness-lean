import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric
import Uniruledness.AbelianCover.CoordinateProductPullback
import Uniruledness.AbelianCover.CoordinatePullbackComposition

/-! Compatibility of collar metrics with changes of slice coordinates. -/

namespace Uniruledness.AbelianCover

open Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Radial := PUnit.{1}
private abbrev Collar (I : Type*) := V (Radial ⊕ I)

/-- Change the slice chart, leaving the collar's signed radial
coordinate fixed. -/
def coordinateCollarSliceMap (f : V I → V J) : Collar I → Collar J := coordinateProductMap id f

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem coordinateCollarSliceMap_point (f : V I → V J) (s : ℝ) (x : V I) :
    coordinateCollarSliceMap f (collarCoordinatePoint s x) = collarCoordinatePoint s (f x) := rfl

omit [DecidableEq J] in
/-- A slice change of coordinates pulls back each slice metric, with
the radial coefficient and radial coordinate unchanged. -/
theorem coordinateMetricPullback_collarSliceMap (h : ℝ → V J → Matrix J J ℝ)
    (f : V I → V J) (z : Collar I) (hf : DifferentiableAt ℝ f (collarCoordinateComponents z).2) :
    coordinateMetricPullback (collarCoordinateMetric h) (coordinateCollarSliceMap f) z =
      collarCoordinateMetric (fun s => coordinateMetricPullback (h s) f) z := by
  let p := collarCoordinateComponents z
  let g₁ : V Radial → Matrix Radial Radial ℝ := fun _ => 1
  let G := productCoordinateMetric g₁ (h p.1)
  let F := coordinateCollarSliceMap f
  have hG : collarCoordinateMetric h (F z) = G (F z) := rfl
  change coordinateMetricPullback (collarCoordinateMetric h) F z = _
  calc
    _ = coordinateMetricPullback G F z := by
      let D := coordinateJacobianMatrix F z
      change Dᵀ * collarCoordinateMetric h (F z) * D = Dᵀ * G (F z) * D
      rw [hG]
    _ = productCoordinateMetric (coordinateMetricPullback g₁ id) (coordinateMetricPullback (h p.1) f) z :=
      coordinateMetricPullback_product g₁ (h p.1) id f z differentiableAt_id hf
    _ = _ := by rw [coordinateMetricPullback_id]; rfl

omit [DecidableEq J] in
theorem coordinateMetricPullback_smul_add (g h : V J → Matrix J J ℝ) (f : V I → V J)
    (z : V I) (a b : ℝ) :
    coordinateMetricPullback (fun x => a • g x + b • h x) f z =
      a • coordinateMetricPullback g f z + b • coordinateMetricPullback h f z := by
  simp only [coordinateMetricPullback, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [DecidableEq J] in
/-- The radial bend and the interpolation to a product collar commute
with slice chart changes. The same radial radius and interpolation
functions can therefore be used in all compatible slice charts. -/
theorem coordinateMetricPullback_interpolatedCollar
    (G : ℝ → V J → Matrix J J ℝ) (P : V J → Matrix J J ℝ)
    (G' : ℝ → V I → Matrix I I ℝ) (P' : V I → Matrix I I ℝ)
    (f : V I → V J) (r τ : ℝ → ℝ) (z : Collar I)
    (hf : DifferentiableAt ℝ f (collarCoordinateComponents z).2)
    (hG : coordinateMetricPullback (G (r (collarCoordinateComponents z).1)) f (collarCoordinateComponents z).2 =
      G' (r (collarCoordinateComponents z).1) (collarCoordinateComponents z).2)
    (hP : coordinateMetricPullback P f (collarCoordinateComponents z).2 = P' (collarCoordinateComponents z).2) :
    coordinateMetricPullback (collarCoordinateMetric (fun s x => (1 - τ s) • G (r s) x + τ s • P x))
      (coordinateCollarSliceMap f) z =
      collarCoordinateMetric (fun s x => (1 - τ s) • G' (r s) x + τ s • P' x) z := by
  rw [coordinateMetricPullback_collarSliceMap _ f z hf]
  unfold collarCoordinateMetric
  simp only [coordinateMetricPullback_smul_add, hG, hP]

end

end Uniruledness.AbelianCover

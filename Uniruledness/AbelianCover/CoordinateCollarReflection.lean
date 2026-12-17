import Uniruledness.AbelianCover.CoordinateGeodesicBentMetric

/-! Reflecting the radial coordinate to attach two collars. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private abbrev V (I : Type*) := I → ℝ
private abbrev Indices (J : Type*) := PUnit.{1} ⊕ J
private abbrev Collar (J : Type*) := V (Indices J)

/-- The smooth positive-scalar-curvature condition is preserved by an
invertible smooth change of coordinates. -/
theorem positiveSmoothCoordinateMetricAt_pullback (g : V J → Matrix J J ℝ) (f : V I → V J) (x : V I)
    (L : V I ≃L[ℝ] V J) (hL : HasFDerivAt f (L : V I →L[ℝ] V J) x)
    (hf : ContDiffAt ℝ ∞ f x) (hg : positiveSmoothCoordinateMetricAt g (f x))
    (hSymm : ∀ᶠ y in 𝓝 (f x), ∀ i j, g y i j = g y j i) :
    positiveSmoothCoordinateMetricAt (coordinateMetricPullback g f) x := by
  obtain ⟨hPD, hSmooth, hScalar⟩ := hg
  have hG := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
  have hPull := coordinateMetricPullback_isUnit_det g f x L hL hG
  refine ⟨coordinateMetricPullback_posDef_of_isUnit_det g f x hPD hPull, fun i j => ?_, ?_⟩
  · exact coordinateMetricPullback_contDiffAt g f x (by simpa using hf) hSmooth i j
  · rw [coordinateScalarCurvature_pullback g f x L hL (hf.of_le (by simp))
      (fun i j => (hSmooth i j).of_le (by simp)) hG hSymm]
    exact hScalar

private def radialReflectionSign (k : Indices J) : ℝ := k.elim (fun _ => -1) (fun _ => 1)

/-- Reverse radial direction and keep the slice coordinates fixed. -/
def coordinateCollarReflection : Collar J →L[ℝ] Collar J :=
  ContinuousLinearMap.pi fun i => radialReflectionSign i • ContinuousLinearMap.proj i

omit [Fintype J] [DecidableEq J] in
theorem coordinateCollarReflection_point (t : ℝ) (x : V J) :
    coordinateCollarReflection (collarCoordinatePoint t x) = collarCoordinatePoint (-t) x := by
  funext i
  cases i <;> simp [coordinateCollarReflection, radialReflectionSign, collarCoordinatePoint]

omit [Fintype J] [DecidableEq J] in
private theorem coordinateCollarReflection_involutive : Function.Involutive (coordinateCollarReflection (J := J)) := by
  intro z
  funext i
  cases i <;> simp [coordinateCollarReflection, radialReflectionSign]

private def coordinateCollarReflectionEquiv : Collar J ≃L[ℝ] Collar J :=
  (LinearEquiv.ofBijective (coordinateCollarReflection (J := J)).toLinearMap
    coordinateCollarReflection_involutive.bijective).toContinuousLinearEquiv

private theorem coordinateJacobianMatrix_coordinateCollarReflection (z : Collar J) :
    coordinateJacobianMatrix coordinateCollarReflection z = Matrix.diagonal radialReflectionSign := by
  unfold coordinateJacobianMatrix
  rw [(coordinateCollarReflection (J := J)).hasFDerivAt.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, coordinateCollarReflection, Matrix.diagonal_apply, Pi.single_apply]

/-- Reflecting the radial coordinate pulls the collar back by reflecting its
time-dependent slice metric, with the unit radial coefficient unchanged. -/
theorem coordinateMetricPullback_collarReflection (h : ℝ → V J → Matrix J J ℝ) :
    coordinateMetricPullback (collarCoordinateMetric h) coordinateCollarReflection =
      collarCoordinateMetric (fun t => h (-t)) := by
  funext z
  let p := collarCoordinateComponents z
  have hZ : collarCoordinatePoint p.1 p.2 = z := by
    funext i
    cases i with
    | inl k => cases k; rfl
    | inr k => rfl
  rw [← hZ]
  unfold coordinateMetricPullback
  simp only [coordinateJacobianMatrix_coordinateCollarReflection, Matrix.diagonal_transpose,
    coordinateCollarReflection_point]
  ext (i | i) (j | j) <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, radialReflectionSign, collarCoordinateMetric,
      collarCoordinateComponents_point]

/-- Positive scalar curvature and smooth positive definiteness transfer to
the reflected collar at the reflected point. -/
theorem coordinateCollarReflection_positiveSmoothAt (h : ℝ → V J → Matrix J J ℝ) (t : ℝ) (x : V J)
    (hg : positiveSmoothCoordinateMetricAt (collarCoordinateMetric h) (collarCoordinatePoint (-t) x))
    (hSymm : ∀ᶠ z in 𝓝 (collarCoordinatePoint (-t) x), ∀ i j,
      collarCoordinateMetric h z i j = collarCoordinateMetric h z j i) :
    positiveSmoothCoordinateMetricAt (collarCoordinateMetric (fun s => h (-s))) (collarCoordinatePoint t x) := by
  rw [← coordinateMetricPullback_collarReflection]
  apply positiveSmoothCoordinateMetricAt_pullback (L := coordinateCollarReflectionEquiv)
  · exact coordinateCollarReflection.hasFDerivAt
  · have h : ContDiff ℝ ∞ (coordinateCollarReflection (J := J) : Collar J → Collar J) :=
      (coordinateCollarReflection (J := J)).contDiff
    exact h.contDiffAt
  · simpa only [coordinateCollarReflection_point] using hg
  · simpa only [coordinateCollarReflection_point] using hSymm

end

end Uniruledness.AbelianCover

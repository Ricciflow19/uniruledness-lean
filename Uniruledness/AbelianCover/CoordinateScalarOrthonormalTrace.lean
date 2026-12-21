import Uniruledness.AbelianCover.CoordinateRicciTrace

/-!
# Scalar curvature as the double curvature trace in an orthonormal chart
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
private abbrev V := I → ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a point with orthonormal coordinate vectors, the coordinate
scalar curvature is the double trace of the actual curvature
endomorphisms. -/
theorem coordinateScalarCurvature_eq_double_trace_at_identity_metric
    (g : V (I := I) → Matrix I I ℝ) (x : V (I := I)) (hG : g x = 1)
    (hΓ : ∀ i j k, ContDiffAt ℝ 1 (fun y => coordinateChristoffel g y i j k) x)
    (hSymm : ∀ᶠ y in 𝓝 x, ∀ i j, g y i j = g y j i) :
    coordinateScalarCurvature g (coordinateChristoffel g) x =
      ∑ i : I, ∑ j : I,
        (coordinateCurvatureEndomorphism g x (Pi.single j 1) (Pi.single i 1) *ᵥ Pi.single i 1) j := by
  unfold coordinateScalarCurvature
  rw [hG, inv_one, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h := coordinateRicciTraceMap_trace g x (Pi.single i 1) (Pi.single i 1) hΓ hSymm
  rw [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col] at h
  simp only [Matrix.transpose_apply] at h
  rw [← h, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ I), LinearMap.toMatrix_eq_toMatrix']
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix'_apply, coordinateRicciTraceMap_apply]

end

end Uniruledness.AbelianCover

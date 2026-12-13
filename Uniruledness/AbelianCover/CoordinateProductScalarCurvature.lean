import Uniruledness.AbelianCover.BlockPositiveDefinite
import Uniruledness.AbelianCover.CoordinateMetricGerms
import Uniruledness.AbelianCover.CoordinateMetricRegularity

/-! Scalar curvature of a product of variable coordinate metrics. -/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The product of two twice continuously differentiable coordinate
metrics has scalar curvature equal to the sum of the two curvatures. -/
theorem coordinateScalarCurvature_product_of_contDiffAt
    (g : (I → ℝ) → Matrix I I ℝ) (h : (J → ℝ) → Matrix J J ℝ) (z : I ⊕ J → ℝ)
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun x => g x i j) (firstCoordinateProjection z))
    (hh : ∀ i j, ContDiffAt ℝ 2 (fun x => h x i j) (secondCoordinateProjection z))
    (hgDet : IsUnit (g (firstCoordinateProjection z)).det) (hhDet : IsUnit (h (secondCoordinateProjection z)).det) :
    coordinateScalarCurvature (productCoordinateMetric g h) (coordinateChristoffel (productCoordinateMetric g h)) z =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection z) +
        coordinateScalarCurvature h (coordinateChristoffel h) (secondCoordinateProjection z) := by
  have hRegG := (firstCoordinateProjection (I := I) (J := J)).continuous.continuousAt.eventually
    (coordinateMatrix_eventually_nonsingular_differentiable hg hgDet)
  have hRegH := (secondCoordinateProjection (I := I) (J := J)).continuous.continuousAt.eventually
    (coordinateMatrix_eventually_nonsingular_differentiable hh hhDet)
  have hΓ : coordinateChristoffel (productCoordinateMetric g h) =ᶠ[𝓝 z]
      productConnectionField (coordinateChristoffel g) (coordinateChristoffel h) :=
    (hRegG.and hRegH).mono fun y hy => coordinateChristoffel_product g h y hy.1.1 hy.2.1 hy.1.2 hy.2.2
  rw [coordinateScalarCurvature_congr (.of_forall fun _ => rfl) hΓ]
  exact coordinateScalarCurvature_product g h _ _ z hgDet hhDet
    (fun k i j => (coordinateChristoffel_contDiffAt hg hgDet k i j).differentiableAt (by norm_num))
    (fun k i j => (coordinateChristoffel_contDiffAt hh hhDet k i j).differentiableAt (by norm_num))

omit [DecidableEq I] [DecidableEq J] in
theorem productCoordinateMetric_posDef
    (g : (I → ℝ) → Matrix I I ℝ) (h : (J → ℝ) → Matrix J J ℝ) (z : I ⊕ J → ℝ)
    (hg : (g (firstCoordinateProjection z)).PosDef) (hh : (h (secondCoordinateProjection z)).PosDef) :
    (productCoordinateMetric g h z).PosDef := fromBlocks_zero_posDef hg hh

omit [DecidableEq I] [DecidableEq J] in
theorem productCoordinateMetric_contDiffAt
    (g : (I → ℝ) → Matrix I I ℝ) (h : (J → ℝ) → Matrix J J ℝ) (z : I ⊕ J → ℝ) (n : ℕ∞ω)
    (hg : ∀ i j, ContDiffAt ℝ n (fun x => g x i j) (firstCoordinateProjection z))
    (hh : ∀ i j, ContDiffAt ℝ n (fun x => h x i j) (secondCoordinateProjection z)) (i j : I ⊕ J) :
    ContDiffAt ℝ n (fun y => productCoordinateMetric g h y i j) z := by
  rcases i with i | i <;> rcases j with j | j
  · exact (hg i j).comp z (firstCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt
  · exact contDiffAt_const
  · exact contDiffAt_const
  · exact (hh i j).comp z (secondCoordinateProjection (I := I) (J := J)).contDiff.contDiffAt

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.InnerProductSpace.PiL2
import Uniruledness.AbelianCover.FermatFlatScalarCurvature

/-!
# Scalar curvature in local coordinates on a product with the Fermat curve
-/

namespace Uniruledness.AbelianCover

open Filter Matrix Set
open scoped Topology Manifold

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The product formula only requires the coefficients of the
nonconstant metric on a neighborhood in its coordinate chart. -/
theorem coordinateScalarCurvature_product_const_local
    (g : (I → ℝ) → Matrix I I ℝ) (h : Matrix J J ℝ) (x : I ⊕ J → ℝ)
    (hG : ∀ᶠ y in 𝓝 (firstCoordinateProjection x),
      IsUnit (g y).det ∧ ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y)
    (hh : IsUnit h.det)
    (hChr : ∀ k i j, DifferentiableAt ℝ (fun y => coordinateChristoffel g y k i j)
      (firstCoordinateProjection x)) :
    coordinateScalarCurvature (productCoordinateMetric g (fun _ => h))
      (coordinateChristoffel (productCoordinateMetric g (fun _ => h))) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection x) := by
  let B := productCoordinateMetric g (fun _ => h)
  have hP : coordinateChristoffel B =ᶠ[𝓝 x]
      productConnectionField (coordinateChristoffel g) (coordinateChristoffel (fun _ => h)) := by
    have hNear := (firstCoordinateProjection : (I ⊕ J → ℝ) →L[ℝ] (I → ℝ)).continuous.continuousAt.eventually hG
    filter_upwards [hNear] with y hy
    exact coordinateChristoffel_product g (fun _ => h) y hy.1 hh hy.2
      (fun i j => differentiableAt_const (h i j))
  rw [coordinateScalarCurvature_congr (EventuallyEq.rfl : B =ᶠ[𝓝 x] B) hP]
  rw [coordinateScalarCurvature_product g (fun _ => h) _ _ x hG.self_of_nhds.1 hh hChr]
  · rw [coordinateScalarCurvature_const, add_zero]
  · rw [coordinateChristoffel_const h]
    exact fun _ _ _ => differentiableAt_const 0

theorem fermatModelMetricMatrix_eq_one : fermatModelMetricMatrix = 1 := by
  let b := Complex.orthonormalBasisOneI
  have hb (i : Fin 2) : Complex.basisOneI i = b i := by
    rw [← Complex.toBasis_orthonormalBasisOneI] <;> rfl
  ext i j
  rw [fermatModelMetricMatrix, hb i, hb j, Matrix.one_apply]
  exact (orthonormal_iff_ite.mp b.orthonormal) i j

local instance : ChartedSpace ℂ fermatProjectiveComplexCurve := fermatTranslationChartedSpace

/-- Adding the Fermat factor equipped with its translation metric
preserves scalar curvature in the actual product coordinates. -/
theorem fermatProductCoordinateScalarCurvature_eq
    (g : (I → ℝ) → Matrix I I ℝ) (p : fermatProjectiveComplexCurve) (x : I ⊕ Fin 2 → ℝ)
    (hF : fermatRealCoordinateEquiv (secondCoordinateProjection x) ∈ (chartAt ℂ p).target)
    (hG : ∀ᶠ y in 𝓝 (firstCoordinateProjection x),
      IsUnit (g y).det ∧ ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y)
    (hChr : ∀ k i j, DifferentiableAt ℝ (fun y => coordinateChristoffel g y k i j)
      (firstCoordinateProjection x)) :
    coordinateScalarCurvature (productCoordinateMetric g (fermatCoordinateMetric p))
      (coordinateChristoffel (productCoordinateMetric g (fermatCoordinateMetric p))) x =
      coordinateScalarCurvature g (coordinateChristoffel g) (firstCoordinateProjection x) := by
  let s : (I ⊕ Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := secondCoordinateProjection
  have hNear := (fermatRealCoordinateEquiv.continuous.comp s.continuous).continuousAt.eventually
    ((chartAt ℂ p).open_target.eventually_mem hF)
  have hEq : productCoordinateMetric g (fermatCoordinateMetric p) =ᶠ[𝓝 x]
      productCoordinateMetric g (fun _ => fermatModelMetricMatrix) := by
    filter_upwards [hNear] with y hy
    change fermatRealCoordinateEquiv (secondCoordinateProjection y) ∈ (chartAt ℂ p).target at hy
    unfold productCoordinateMetric
    rw [fermatCoordinateMetric_eq_model p (secondCoordinateProjection y) hy]
  rw [coordinateScalarCurvature_metric_congr hEq]
  apply coordinateScalarCurvature_product_const_local g fermatModelMetricMatrix x hG _ hChr
  simp [fermatModelMetricMatrix_eq_one]

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ConformalEuclideanRicciTrace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scalar curvature in conformally Euclidean coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators ContDiff Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coordinate Hessian of a real potential. -/
def coordinateHessian (u : (I → ℝ) → ℝ) (x : I → ℝ) (i j : I) : ℝ :=
  coordinatePartial (fun y => coordinatePartial u y j) x i

private theorem coordinatePartial_differentiableAt {u : (I → ℝ) → ℝ} {x : I → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (i : I) :
    DifferentiableAt ℝ (fun y => coordinatePartial u y i) x := by
  have hu' : ContDiffAt ℝ (1 + 1) u x := by
    convert hu using 1
    norm_num
  exact (hu'.fderiv_right_succ.clm_apply contDiffAt_const).differentiableAt (by simp)

/-- On the germ of a smooth potential, differentiating the conformal
connection gives its algebraic expression in the Hessian. -/
theorem connectionCoordinateDerivative_conformalEuclideanMetric (u : (I → ℝ) → ℝ) (x : I → ℝ)
    (hu : ContDiffAt ℝ 2 u x) :
    connectionCoordinateDerivative (coordinateChristoffel (conformalEuclideanMetric u)) x =
      conformalEuclideanConnectionDerivative (coordinateHessian u x) := by
  have hNear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 u y := hu.eventually (by norm_num)
  funext l k i j
  have hEq : (fun y => coordinateChristoffel (conformalEuclideanMetric u) y k i j) =ᶠ[𝓝 x]
      (fun y => conformalEuclideanConnection (coordinatePartial u y) k i j) :=
    hNear.mono (fun y hy => congrFun (congrFun (congrFun
      (coordinateChristoffel_conformalEuclideanMetric u y (hy.differentiableAt (by simp))) k) i) j)
  unfold connectionCoordinateDerivative conformalEuclideanConnectionDerivative
  unfold coordinatePartial
  rw [hEq.fderiv_eq]
  let p (a : I) := fun y => coordinatePartial u y a
  let d (a b : I) := (1 : Matrix I I ℝ) a b
  have hD (a : I) : DifferentiableAt ℝ (p a) x := coordinatePartial_differentiableAt hu a
  have h := ((((hD i).hasFDerivAt.const_mul (d k j)).add ((hD j).hasFDerivAt.const_mul (d k i))).sub
    ((hD k).hasFDerivAt.const_mul (d i j))).fderiv
  change fderiv ℝ (fun y => d k j * p i y + d k i * p j y - d i j * p k y) x = _ at h
  change fderiv ℝ (fun y => d k j * p i y + d k i * p j y - d i j * p k y) x (Pi.single l 1) =
    d k j * coordinateHessian u x l i + d k i * coordinateHessian u x l j - d i j * coordinateHessian u x l k
  rw [h]
  simp [coordinateHessian, coordinatePartial, p]

/-- Scalar curvature of a conformally Euclidean metric in terms of
the coordinate Laplacian and squared gradient of its potential. -/
theorem coordinateScalarCurvature_conformalEuclideanMetric (u : (I → ℝ) → ℝ) (x : I → ℝ)
    (hu : ContDiffAt ℝ 2 u x) :
    coordinateScalarCurvature (conformalEuclideanMetric u) (coordinateChristoffel (conformalEuclideanMetric u)) x =
      (Real.exp (2 * u x))⁻¹ *
        (-2 * ((Fintype.card I : ℝ) - 1) * (∑ i, coordinateHessian u x i i) -
          ((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) - 2) * (∑ i, (coordinatePartial u x i)^2)) := by
  unfold coordinateScalarCurvature
  rw [conformalEuclideanMetric_inv, connectionCoordinateDerivative_conformalEuclideanMetric u x hu,
    coordinateChristoffel_conformalEuclideanMetric u x (hu.differentiableAt (by simp))]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, conformalEuclideanRicci_trace]

end

end Uniruledness.AbelianCover

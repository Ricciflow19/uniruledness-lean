import Uniruledness.AbelianCover.ConformalRicciContraction
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Scalar curvature of a conformal Euclidean metric
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped BigOperators Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem conformalConnection_coordinateDerivative (a : (I → ℝ) → I → ℝ) (x : I → ℝ)
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x) :
    connectionCoordinateDerivative (fun y => conformalConnectionCoefficients (a y)) x =
      conformalConnectionDerivative (fun l i => coordinatePartial (fun y => a y i) x l) := by
  funext l k i j
  unfold connectionCoordinateDerivative conformalConnectionDerivative conformalConnectionCoefficients coordinatePartial
  let D : Matrix I I ℝ := 1
  change fderiv ℝ (fun y => a y i * D k j + a y j * D k i - a y k * D i j) x (Pi.single l 1) = _
  have h := (((ha i).hasFDerivAt.mul_const (D k j)).fun_add
    ((ha j).hasFDerivAt.mul_const (D k i))).fun_sub ((ha k).hasFDerivAt.mul_const (D i j))
  rw [h.fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul, D]
  ring

/-- The conformal scalar curvature formula only uses the conformal
factor and the connection in a neighborhood of the point. -/
theorem conformalCoordinateMetric_scalarCurvature_eq_of_eventually (scale : (I → ℝ) → ℝ)
    (x : I → ℝ) (hScale : ∀ᶠ y in 𝓝 x, scale y ≠ 0) (a : (I → ℝ) → I → ℝ)
    (hA : ∀ᶠ y in 𝓝 x, ∀ i, a y i = coordinatePartial scale y i / (2 * scale y))
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x) :
    coordinateScalarCurvature (conformalCoordinateMetric scale)
        (coordinateChristoffel (conformalCoordinateMetric scale)) x =
      (scale x)⁻¹ * (-2 * (Fintype.card I - 1 : ℝ) *
          (∑ i, coordinatePartial (fun y => a y i) x i) -
        (Fintype.card I - 1 : ℝ) * (Fintype.card I - 2 : ℝ) * (a x ⬝ᵥ a x)) := by
  have hConnection : coordinateChristoffel (conformalCoordinateMetric scale) =ᶠ[𝓝 x]
      fun y => conformalConnectionCoefficients (a y) := by
    filter_upwards [hScale, hA] with y hy hAy
    rw [show a y = fun i => coordinatePartial scale y i / (2 * scale y) from funext hAy]
    funext k i j
    exact conformalCoordinateMetric_christoffel_eq scale y hy k i j
  have hDerivative : connectionCoordinateDerivative
      (coordinateChristoffel (conformalCoordinateMetric scale)) x =
        connectionCoordinateDerivative (fun y => conformalConnectionCoefficients (a y)) x := by
    funext l k i j
    have hCoeff : (fun y => coordinateChristoffel (conformalCoordinateMetric scale) y k i j) =ᶠ[𝓝 x]
        fun y => conformalConnectionCoefficients (a y) k i j :=
      hConnection.mono (fun _ h => congrFun (congrFun (congrFun h k) i) j)
    unfold connectionCoordinateDerivative coordinatePartial
    rw [hCoeff.fderiv_eq (𝕜 := ℝ)]
  have hInverse : (conformalCoordinateMetric scale x)⁻¹ =
      (scale x)⁻¹ • (1 : Matrix I I ℝ) := by
    let : Invertible (scale x) := invertibleOfNonzero hScale.self_of_nhds
    rw [conformalCoordinateMetric, Matrix.inv_smul (1 : Matrix I I ℝ) (scale x) (by simp),
      invOf_eq_inv, inv_one]
  unfold coordinateScalarCurvature
  rw [hConnection.self_of_nhds, hInverse, hDerivative, conformalConnection_coordinateDerivative a x ha,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, conformalRicci_trace, smul_eq_mul]

/-- The scalar curvature of a conformal Euclidean metric is the
Ricci trace divided by the metric factor. -/
theorem conformalCoordinateMetric_scalarCurvature_eq (scale : (I → ℝ) → ℝ)
    (hScale : ∀ x, scale x ≠ 0) (x : I → ℝ)
    (a : (I → ℝ) → I → ℝ)
    (hA : ∀ y i, a y i = coordinatePartial scale y i / (2 * scale y))
    (ha : ∀ i, DifferentiableAt ℝ (fun y => a y i) x) :
    coordinateScalarCurvature (conformalCoordinateMetric scale)
        (coordinateChristoffel (conformalCoordinateMetric scale)) x =
      (scale x)⁻¹ * (-2 * (Fintype.card I - 1 : ℝ) *
          (∑ i, coordinatePartial (fun y => a y i) x i) -
        (Fintype.card I - 1 : ℝ) * (Fintype.card I - 2 : ℝ) * (a x ⬝ᵥ a x)) :=
  conformalCoordinateMetric_scalarCurvature_eq_of_eventually scale x
    (Eventually.of_forall hScale) a (Eventually.of_forall hA) ha

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.CoordinateLeviCivita

/-!
# Real Levi–Civita coefficients for conformal Euclidean metrics
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A conformal Euclidean metric in real coordinates. -/
def conformalCoordinateMetric (scale : (I → ℝ) → ℝ) (x : I → ℝ) : Matrix I I ℝ :=
  scale x • 1

/-- The connection determined by the directional half-derivatives
of the logarithmic conformal factor. -/
def conformalConnectionCoefficients (a : I → ℝ) (k i j : I) : ℝ :=
  a i * (1 : Matrix I I ℝ) k j + a j * (1 : Matrix I I ℝ) k i -
    a k * (1 : Matrix I I ℝ) i j

theorem conformalCoordinateMetric_isUnit_det (scale : (I → ℝ) → ℝ) (x : I → ℝ)
    (hScale : scale x ≠ 0) : IsUnit (conformalCoordinateMetric scale x).det := by
  simp only [conformalCoordinateMetric, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (isUnit_iff_ne_zero.mpr hScale).pow _

private theorem conformalCoordinateMetric_derivative (scale : (I → ℝ) → ℝ) (x : I → ℝ)
    (a i j : I) :
    metricCoordinateDerivative (conformalCoordinateMetric scale) x a i j =
      coordinatePartial scale x a * (1 : Matrix I I ℝ) i j := by
  by_cases hij : i = j
  · subst j
    simp [metricCoordinateDerivative, conformalCoordinateMetric, Matrix.one_apply]
  · simp [metricCoordinateDerivative, conformalCoordinateMetric, Matrix.one_apply, hij, coordinatePartial]

/-- The actual coordinate Christoffel symbols of a conformal
Euclidean metric are expressed by the derivatives of its scalar
factor. -/
theorem conformalCoordinateMetric_christoffel_eq (scale : (I → ℝ) → ℝ) (x : I → ℝ)
    (hScale : scale x ≠ 0) (k i j : I) :
    coordinateChristoffel (conformalCoordinateMetric scale) x k i j =
      conformalConnectionCoefficients (fun a => coordinatePartial scale x a / (2 * scale x)) k i j := by
  let g := conformalCoordinateMetric scale
  let Γ := coordinateChristoffel g x
  let a (l : I) := coordinatePartial scale x l / (2 * scale x)
  have h := coordinateChristoffel_lowered g x (conformalCoordinateMetric_isUnit_det scale x hScale) k i j
  change ((scale x • (1 : Matrix I I ℝ)) *ᵥ fun l => Γ l i j) k =
    (1 / 2 : ℝ) * (metricCoordinateDerivative g x i j k + metricCoordinateDerivative g x j i k -
      metricCoordinateDerivative g x k i j) at h
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at h
  simp only [Pi.smul_apply, smul_eq_mul, g, conformalCoordinateMetric_derivative] at h
  have hOne (u v : I) : (1 : Matrix I I ℝ) u v = (1 : Matrix I I ℝ) v u := by
    simp [Matrix.one_apply, eq_comm]
  rw [hOne j k, hOne i k] at h
  apply mul_left_cancel₀ hScale
  change scale x * Γ k i j = scale x * conformalConnectionCoefficients a k i j
  rw [h]
  unfold conformalConnectionCoefficients a
  field_simp

end

end Uniruledness.AbelianCover

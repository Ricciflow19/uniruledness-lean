import Uniruledness.AbelianCover.ProductCoordinateDerivatives
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The connection of a conformally Euclidean metric
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev delta (i j : I) : ℝ := (1 : Matrix I I ℝ) i j

/-- The Euclidean metric scaled by the exponential of twice a potential. -/
def conformalEuclideanMetric (u : (I → ℝ) → ℝ) (x : I → ℝ) : Matrix I I ℝ :=
  Real.exp (2 * u x) • 1

/-- Connection coefficients in terms of the coordinate gradient. -/
def conformalEuclideanConnection (p : I → ℝ) (k i j : I) : ℝ :=
  delta k j * p i + delta k i * p j - delta i j * p k

theorem conformalEuclideanMetric_inv (u : (I → ℝ) → ℝ) (x : I → ℝ) :
    (conformalEuclideanMetric u x)⁻¹ = (Real.exp (2 * u x))⁻¹ • 1 := by
  unfold conformalEuclideanMetric
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    mul_inv_cancel₀ (Real.exp_pos _).ne', one_smul]

private theorem conformalEuclideanMetric_derivative (u : (I → ℝ) → ℝ) (x : I → ℝ)
    (hu : DifferentiableAt ℝ u x) (k i j : I) :
    metricCoordinateDerivative (conformalEuclideanMetric u) x k i j =
      (2 * Real.exp (2 * u x) * coordinatePartial u x k) * delta i j := by
  have h := ((hu.hasFDerivAt.const_mul (2 : ℝ)).exp.mul_const (delta i j)).fderiv
  change fderiv ℝ (fun y => Real.exp (2 * u y) * delta i j) x (Pi.single k 1) = _
  rw [h]
  simp only [smul_apply, smul_eq_mul, coordinatePartial]
  ring

/-- The Levi-Civita connection of a conformally Euclidean metric
is determined by the first derivatives of its conformal potential. -/
theorem coordinateChristoffel_conformalEuclideanMetric (u : (I → ℝ) → ℝ) (x : I → ℝ)
    (hu : DifferentiableAt ℝ u x) :
    coordinateChristoffel (conformalEuclideanMetric u) x =
      conformalEuclideanConnection (coordinatePartial u x) := by
  funext k i j
  let t := Real.exp (2 * u x)
  let p := coordinatePartial u x
  rw [coordinateChristoffel, conformalEuclideanMetric_inv]
  simp_rw [conformalEuclideanMetric_derivative u x hu]
  change (1 / 2 : ℝ) * (∑ l, (t⁻¹ * delta k l) *
    (2 * t * p i * delta j l + 2 * t * p j * delta i l - 2 * t * p l * delta i j)) = _
  have hx : (∑ l, (t⁻¹ * delta k l) *
      (2 * t * p i * delta j l + 2 * t * p j * delta i l - 2 * t * p l * delta i j)) =
      t⁻¹ * (2 * t * p i * delta j k + 2 * t * p j * delta i k - 2 * t * p k * delta i j) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [Matrix.one_apply, Ne.symm hl]
    · simp
  rw [hx]
  have hδ (a b : I) : delta a b = delta b a := by simp [Matrix.one_apply, eq_comm]
  rw [hδ j k, hδ i k]
  change (1 / 2 : ℝ) * (t⁻¹ * _) = delta k j * p i + delta k i * p j - delta i j * p k
  have ht : t ≠ 0 := (Real.exp_pos (2 * u x)).ne'
  field_simp [ht]

end

end Uniruledness.AbelianCover

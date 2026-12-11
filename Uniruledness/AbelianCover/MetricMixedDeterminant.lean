import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Mixed volume and the trace relative to a metric matrix
-/

namespace Uniruledness.AbelianCover

open Polynomial

noncomputable section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The linear coefficient of the determinant of a perturbation of a
nonsingular matrix is its determinant times the relative trace. -/
theorem mixedDeterminant_coeff_one (A B : Matrix n n R) (hA : IsUnit A.det) :
    (Matrix.det (A.map C + (X : R[X]) • B.map C)).coeff 1 =
      A.det * Matrix.trace (A⁻¹ * B) := by
  let M := A⁻¹ * B
  have hM : A * M = B := A.mul_nonsing_inv_cancel_left B hA
  have hMul : A.map C * M.map C = B.map C := by
    rw [← Matrix.map_mul, hM]
  have hFactor : A.map C + (X : R[X]) • B.map C =
      A.map C * (1 + (X : R[X]) • M.map C) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_smul_comm, hMul]
  have hDet : (A.map C).det = C A.det := (Polynomial.C.map_det A).symm
  rw [hFactor, Matrix.det_mul, hDet, Polynomial.coeff_C_mul,
    Matrix.coeff_det_one_add_X_smul_one]

/-- The volume derivative at the reference form is the same trace
formula, expressed as evaluation of a polynomial derivative. -/
theorem mixedDeterminant_derivative_at_zero (A B : Matrix n n R) (hA : IsUnit A.det) :
    (derivative (Matrix.det (A.map C + (X : R[X]) • B.map C))).eval 0 =
      A.det * Matrix.trace (A⁻¹ * B) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simpa only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one, one_mul] using
    mixedDeterminant_coeff_one A B hA

/-- Reversing the perturbing form reverses the trace term. This is the
sign used when passing from the Ricci form to the canonical class. -/
theorem canonicalMixedDeterminant_coeff_one (A B : Matrix n n R) (hA : IsUnit A.det) :
    (Matrix.det (A.map C + (X : R[X]) • (-B).map C)).coeff 1 =
      -(A.det * Matrix.trace (A⁻¹ * B)) := by
  rw [mixedDeterminant_coeff_one A (-B) hA, mul_neg, Matrix.trace_neg, mul_neg]

end

end Uniruledness.AbelianCover

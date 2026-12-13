import Uniruledness.AbelianCover.ProductRicciCoordinates

/-!
# Ricci contraction in unit-speed collar coordinates
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

private abbrev Radial := PUnit.{1}
private abbrev normalIndex : Radial ⊕ I := Sum.inl PUnit.unit

/-- The connection pattern of a metric `ds² + h(s)`. Here `a` is the
connection of the slice, `S` is its shape operator, and `T` is the
normal component of the covariant derivative of two slice vectors. -/
def collarConnectionCoefficients (a : I → I → I → ℝ) (S T : Matrix I I ℝ) :
    Radial ⊕ I → Radial ⊕ I → Radial ⊕ I → ℝ
  | .inr k, .inr i, .inr j => a k i j
  | .inr k, .inl _, .inr j => S k j
  | .inr k, .inr i, .inl _ => S k i
  | .inl _, .inr i, .inr j => T i j
  | _, _, _ => 0

omit [DecidableEq I] in
private theorem collarRicci_normal
    (a : I → I → I → ℝ) (S T : Matrix I I ℝ)
    (da : Radial ⊕ I → I → I → I → ℝ) (dS dT : Radial ⊕ I → Matrix I I ℝ) :
    ricciFromConnection (collarConnectionCoefficients a S T)
      (fun l => collarConnectionCoefficients (da l) (dS l) (dT l)) normalIndex normalIndex =
      -(dS normalIndex).trace - (S * S).trace := by
  simp only [ricciFromConnection, normalIndex, Fintype.sum_sum_type,
    collarConnectionCoefficients, mul_zero, zero_sub, zero_add,
    Finset.sum_const_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

omit [DecidableEq I] in
private theorem collarRicci_tangential
    (a : I → I → I → ℝ) (S T : Matrix I I ℝ)
    (da : Radial ⊕ I → I → I → I → ℝ) (dS dT : Radial ⊕ I → Matrix I I ℝ) (i j : I) :
    ricciFromConnection (collarConnectionCoefficients a S T)
      (fun l => collarConnectionCoefficients (da l) (dS l) (dT l)) (.inr i) (.inr j) =
      ricciFromConnection a (fun l => da (.inr l)) i j + dT normalIndex i j +
        S.trace * T i j - (T * S) j i - (T * S) i j := by
  simp only [ricciFromConnection, normalIndex, Fintype.sum_sum_type, Fintype.sum_unique,
    collarConnectionCoefficients, mul_zero, zero_mul, zero_add,
    Finset.sum_const_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mul_comm (S _ j)]
  ring

private theorem collarMetric_relativeTrace (B : Matrix I I ℝ) (hB : IsUnit B.det)
    (C : Matrix (Radial ⊕ I) (Radial ⊕ I) ℝ) :
    (((fromBlocks (1 : Matrix Radial Radial ℝ) 0 0 B)⁻¹) * C).trace =
      C normalIndex normalIndex + (B⁻¹ * Matrix.of (fun i j => C (.inr i) (.inr j))).trace := by
  rw [productMetric_inverse _ _ (by simp) hB, inv_one]
  simp [Matrix.trace, Fintype.sum_sum_type, Matrix.mul_apply, normalIndex]

/-- The scalar contraction from the slice Ricci tensor, the shape
coefficients, and their first radial derivatives. -/
def collarScalarCurvatureExpression (B Ric S T dS dT : Matrix I I ℝ) : ℝ :=
  -dS.trace - (S * S).trace + (B⁻¹ * (Ric + dT + S.trace • T - (T * S)ᵀ - T * S)).trace

/-- The slice scalar curvature and the radial connection terms give
the scalar curvature of a unit-speed collar. -/
theorem collarScalarFromConnection (B : Matrix I I ℝ) (hB : IsUnit B.det)
    (a : I → I → I → ℝ) (S T : Matrix I I ℝ)
    (da : Radial ⊕ I → I → I → I → ℝ) (dS dT : Radial ⊕ I → Matrix I I ℝ) :
    ((fromBlocks (1 : Matrix Radial Radial ℝ) 0 0 B)⁻¹ *
      ricciFromConnection (collarConnectionCoefficients a S T)
        (fun l => collarConnectionCoefficients (da l) (dS l) (dT l))).trace =
      collarScalarCurvatureExpression B (ricciFromConnection a (fun l => da (.inr l)))
        S T (dS normalIndex) (dT normalIndex) := by
  unfold collarScalarCurvatureExpression
  rw [collarMetric_relativeTrace B hB, collarRicci_normal]
  have hTangential : Matrix.of (fun i j => ricciFromConnection (collarConnectionCoefficients a S T)
      (fun l => collarConnectionCoefficients (da l) (dS l) (dT l)) (.inr i) (.inr j)) =
      ricciFromConnection a (fun l => da (.inr l)) + dT normalIndex + S.trace • T - (T * S)ᵀ - T * S := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul] using collarRicci_tangential a S T da dS dT i j
  rw [hTangential]

/-- Under a radial reparametrization with speed `v` and acceleration `a`,
the new scalar curvature is the weighted sum of the old scalar curvature
and the slice scalar curvature, with a mean-curvature term. -/
theorem collarScalarCurvatureExpression_reparametrize (B Ric S T dS dT : Matrix I I ℝ)
    (hShape : B⁻¹ * T = -S) (v a : ℝ) :
    collarScalarCurvatureExpression B Ric (v • S) (v • T)
      (v^2 • dS + a • S) (v^2 • dT + a • T) =
    v^2 * collarScalarCurvatureExpression B Ric S T dS dT +
      (1 - v^2) * (B⁻¹ * Ric).trace - 2 * a * S.trace := by
  simp only [collarScalarCurvatureExpression, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.transpose_smul, smul_smul, smul_eq_mul,
    hShape, Matrix.trace_neg]
  ring

end

end Uniruledness.AbelianCover

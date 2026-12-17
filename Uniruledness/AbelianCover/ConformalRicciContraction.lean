import Mathlib.Tactic.NoncommRing
import Uniruledness.AbelianCover.ConformalCoordinateConnection

/-!
# The Ricci contraction of a conformal Euclidean connection
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The derivative of a conformal connection is obtained by
differentiating the conformal covector, one coefficient at a time. -/
def conformalConnectionDerivative (d : I → I → ℝ) (l k i j : I) : ℝ :=
  conformalConnectionCoefficients (d l) k i j

private theorem conformalConnection_first_trace (a : I → ℝ) (k l : I) :
    conformalConnectionCoefficients a k k l = a l := by
  by_cases h : k = l
  · subst l
    simp [conformalConnectionCoefficients]
  · simp [conformalConnectionCoefficients, Matrix.one_apply, h]

private theorem conformalConnection_diagonal (a : I → ℝ) (k i : I) :
    conformalConnectionCoefficients a k i i =
      2 * a i * (1 : Matrix I I ℝ) k i - a k := by
  simp [conformalConnectionCoefficients]
  ring

private theorem conformalConnection_square_trace (a : I → ℝ) (i : I) :
    (∑ k, ∑ l, conformalConnectionCoefficients a k i l * conformalConnectionCoefficients a l i k) =
      (Fintype.card I + 2 : ℝ) * a i ^ 2 - 2 * (a ⬝ᵥ a) := by
  let e : I → ℝ := Pi.single i 1
  let B : Matrix I I ℝ := a i • 1
  let C : Matrix I I ℝ := vecMulVec e a
  let D : Matrix I I ℝ := vecMulVec a e
  let A : Matrix I I ℝ := Matrix.of (fun k l => conformalConnectionCoefficients a k i l)
  have hLeft : (∑ k, ∑ l, conformalConnectionCoefficients a k i l *
      conformalConnectionCoefficients a l i k) = (A * A).trace := by
    simp [Matrix.trace, Matrix.mul_apply, A]
  have hA : A = B + C - D := by
    ext k l
    by_cases hk : k = i <;> by_cases hl : l = i <;>
      simp [A, B, C, D, e, conformalConnectionCoefficients, Pi.single_apply,
        Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, hk, hl] <;> ring
  have hSquare : (B + C - D) * (B + C - D) =
      B * B + (B * C + C * B) - (B * D + D * B) +
        C * C + D * D - (C * D + D * C) := by noncomm_ring
  rw [hLeft, hA, hSquare]
  simp only [Matrix.trace_add, Matrix.trace_sub, B, C, D, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one,
    Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, smul_eq_mul,
    e, single_one_dotProduct, dotProduct_single_one, Pi.single_eq_same,
    Pi.smul_apply, dotProduct_smul, smul_eq_mul, one_mul, mul_one]
  ring

/-- Contracting the Ricci matrix cancels all off-diagonal derivative
terms and leaves the divergence and squared length of the conformal
covector. The cardinality here is the real dimension. -/
theorem conformalRicci_trace (a : I → ℝ) (d : I → I → ℝ) :
    (ricciFromConnection (conformalConnectionCoefficients a) (conformalConnectionDerivative d)).trace =
      -2 * (Fintype.card I - 1 : ℝ) * (∑ i, d i i) -
        (Fintype.card I - 1 : ℝ) * (Fintype.card I - 2 : ℝ) * (a ⬝ᵥ a) := by
  have hDerivative₁ (i : I) :
      (∑ k, conformalConnectionDerivative d k k i i) = 2 * d i i - ∑ k, d k k := by
    simp only [conformalConnectionDerivative, conformalConnection_diagonal, Finset.sum_sub_distrib]
    congr 1
    simp [Matrix.one_apply]
  have hDerivative₂ (i : I) :
      (∑ k, conformalConnectionDerivative d i k i k) = (Fintype.card I : ℝ) * d i i := by
    simp [conformalConnectionDerivative, add_comm, conformalConnectionCoefficients,
      Matrix.one_apply, eq_comm, add_sub_cancel_right, nsmul_eq_mul]
  have hProduct₁ (i : I) :
      (∑ k, ∑ l, conformalConnectionCoefficients a k k l * conformalConnectionCoefficients a l i i) =
        (Fintype.card I : ℝ) * (2 * a i ^ 2 - (a ⬝ᵥ a)) := by
    simp only [conformalConnection_first_trace, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    unfold dotProduct
    simp only [conformalConnection_diagonal, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp [Matrix.one_apply, pow_two]
    ring
  have hEntry (i : I) :
      ricciFromConnection (conformalConnectionCoefficients a) (conformalConnectionDerivative d) i i =
        (2 * d i i - ∑ k, d k k) - (Fintype.card I : ℝ) * d i i +
        ((Fintype.card I : ℝ) * (2 * a i ^ 2 - (a ⬝ᵥ a)) -
          (Fintype.card I + 2 : ℝ) * a i ^ 2 + 2 * (a ⬝ᵥ a)) := by
    simp only [ricciFromConnection, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hDerivative₁, hDerivative₂, hProduct₁, conformalConnection_square_trace]
    ring
  change (∑ i, ricciFromConnection (conformalConnectionCoefficients a) (conformalConnectionDerivative d) i i) = _
  have hSquares : a ⬝ᵥ a = ∑ i, a i ^ 2 := by simp [dotProduct, pow_two]
  simp only [hEntry, hSquares, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end

end Uniruledness.AbelianCover

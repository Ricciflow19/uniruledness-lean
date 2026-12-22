import Mathlib.Data.Real.Basic
import Uniruledness.AbelianCover.ProductMetricTrace

/-!
# Coordinate Ricci contraction on a product
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Connection coefficients of a product in coordinates indexed by
the disjoint union of the two coordinate sets. -/
def productConnectionCoefficients (a : I → I → I → ℝ) (b : J → J → J → ℝ) :
    I ⊕ J → I ⊕ J → I ⊕ J → ℝ
  | .inl k, .inl i, .inl j => a k i j
  | .inr k, .inr i, .inr j => b k i j
  | _, _, _ => 0

/-- First derivatives of the product connection in product coordinates. -/
def productConnectionDerivative (da : I → I → I → I → ℝ) (db : J → J → J → J → ℝ) :
    I ⊕ J → I ⊕ J → I ⊕ J → I ⊕ J → ℝ
  | .inl l, .inl k, .inl i, .inl j => da l k i j
  | .inr l, .inr k, .inr i, .inr j => db l k i j
  | _, _, _, _ => 0

/-- The coordinate Ricci formula for a torsion-free connection.
The derivative index is the first argument of the second tensor. -/
def ricciFromConnection (Γ : I → I → I → ℝ) (dΓ : I → I → I → I → ℝ) : Matrix I I ℝ :=
  fun i j => ∑ k, (dΓ k k i j - dΓ j k i k +
    ∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k))

set_option maxHeartbeats 6500000 in
/-- The Ricci tensor of a product connection consists of the two
factor Ricci tensors in its diagonal blocks. -/
theorem ricciFromProductConnection
    (a : I → I → I → ℝ) (da : I → I → I → I → ℝ)
    (b : J → J → J → ℝ) (db : J → J → J → J → ℝ) :
    ricciFromConnection (productConnectionCoefficients a b) (productConnectionDerivative da db) =
      fromBlocks (ricciFromConnection a da) 0 0 (ricciFromConnection b db) := by
  ext (i | i) (j | j) <;>
    simp [ricciFromConnection, productConnectionCoefficients, productConnectionDerivative,
      Fintype.sum_sum_type]

/-- The scalar contraction of the Ricci tensor in product coordinates
is the sum of its factor scalar contractions. -/
theorem scalarFromProductConnection
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (a : I → I → I → ℝ) (da : I → I → I → I → ℝ)
    (b : J → J → J → ℝ) (db : J → J → J → J → ℝ) :
    ((fromBlocks A 0 0 B)⁻¹ *
       ricciFromConnection (productConnectionCoefficients a b) (productConnectionDerivative da db)).trace =
      (A⁻¹ * ricciFromConnection a da).trace + (B⁻¹ * ricciFromConnection b db).trace := by
  rw [ricciFromProductConnection]
  exact productMetric_relativeTrace A _ B _ hA hB

/-- In local coordinates with zero connection and first derivatives
on the second factor, its scalar contraction vanishes. -/
theorem scalarFromProductConnection_of_flat
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (hA : IsUnit A.det) (hB : IsUnit B.det)
    (a : I → I → I → ℝ) (da : I → I → I → I → ℝ) :
    ((fromBlocks A 0 0 B)⁻¹ * ricciFromConnection
       (productConnectionCoefficients a (fun _ _ _ => 0))
       (productConnectionDerivative da (fun _ _ _ _ => 0))).trace =
      (A⁻¹ * ricciFromConnection a da).trace := by
  rw [scalarFromProductConnection A B hA hB]
  have h : (ricciFromConnection (fun _ _ _ : J => 0) (fun _ _ _ _ : J => 0)) = 0 := by
    ext i j
    simp [ricciFromConnection]
  rw [h, Matrix.mul_zero, Matrix.trace_zero, add_zero]

end

end Uniruledness.AbelianCover

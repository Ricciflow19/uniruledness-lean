import Mathlib.Algebra.DualNumber
import Uniruledness.AbelianCover.MetricMixedDeterminant

/-!
# The first jet of a determinant
-/

namespace Uniruledness.AbelianCover

open Polynomial

noncomputable section

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private def polynomialFirstJet (R : Type*) [CommRing R] : R[X] →+* DualNumber R where
  toFun p := ⟨p.coeff 0, p.coeff 1⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by
    apply TrivSqZeroExt.ext
    · exact Polynomial.coeff_one_zero
    · change (1 : R[X]).coeff 1 = 0
      rw [← C_1]
      exact coeff_C_ne_zero (by decide : 1 ≠ 0)
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact Polynomial.coeff_add p q 0
    · exact Polynomial.coeff_add p q 1
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact Polynomial.mul_coeff_zero p q
    · exact Polynomial.mul_coeff_one p q

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The dual-number determinant records the linear coefficient of
the determinant of the corresponding polynomial perturbation. -/
theorem dualNumberDeterminant_snd (A B : Matrix n n R) :
    TrivSqZeroExt.snd (Matrix.det (R := DualNumber R) (fun i j => ⟨A i j, B i j⟩)) =
      (Matrix.det (A.map C + (X : R[X]) • B.map C)).coeff 1 := by
  let T := A.map C + (X : R[X]) • B.map C
  let p := polynomialFirstJet R
  have hm : T.map p = fun i j => (⟨A i j, B i j⟩ : DualNumber R) := by
    apply Matrix.ext
    intro i j
    apply TrivSqZeroExt.ext
    · change (C (A i j) + X * C (B i j)).coeff 0 = A i j
      rw [coeff_add, coeff_X_mul_zero, coeff_C_zero, add_zero]
    · change (C (A i j) + X * C (B i j)).coeff 1 = B i j
      rw [coeff_add, coeff_C_ne_zero (by decide : 1 ≠ 0), coeff_X_mul _ 0, coeff_C_zero, zero_add]
  exact (congrArg TrivSqZeroExt.snd ((p.map_det T).trans (congrArg Matrix.det hm))).symm

end

end Uniruledness.AbelianCover

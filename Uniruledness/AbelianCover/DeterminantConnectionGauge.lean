import Mathlib.Algebra.DualNumber
import Uniruledness.AbelianCover.DeterminantConnectionTrace
import Uniruledness.AbelianCover.MetricMixedDeterminant
import Uniruledness.AbelianCover.ToricCartierChernCocycles

/-!
# The logarithmic determinant in a change of connection frame
-/

namespace Uniruledness.AbelianCover

open Polynomial

noncomputable section

variable {K R n : Type*} [CommRing K] [CommRing R] [Algebra K R]
  [Fintype n] [DecidableEq n]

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

private def derivationFirstJet (d : Derivation K R R) : R →+* DualNumber R where
  toFun x := ⟨x, d x⟩
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact map_add d x y
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change d (x * y) = x * d y + d x * y
      simpa only [smul_eq_mul, mul_comm y (d x)] using d.leibniz x y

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

/-- A derivation of the determinant is the first coefficient of the
determinant of the matrix perturbed in the direction of the derivation. -/
theorem derivation_det_eq_linearCoefficient (d : Derivation K R R) (A : Matrix n n R) :
    d A.det = (Matrix.det (A.map C + (X : R[X]) • (A.map d).map C)).coeff 1 := by
  exact (congrArg TrivSqZeroExt.snd ((derivationFirstJet d).map_det A)).trans
    (dualNumberDeterminant_snd A (A.map d))

/-- Jacobi's determinant identity for derivations over a commutative
ring, expressed using the inverse of the matrix. -/
theorem derivation_det_eq_mul_trace (d : Derivation K R R) (A : Matrix n n R) (hA : IsUnit A.det) :
    d A.det = A.det * Matrix.trace (A⁻¹ * A.map d) :=
  (derivation_det_eq_linearCoefficient d A).trans (mixedDeterminant_coeff_one A (A.map d) hA)

variable {F : Type*} [Field F] [Algebra K F]

/-- Under the usual connection frame change, the trace of the new matrix
is the old trace plus the logarithmic derivative of the frame determinant. -/
theorem determinantConnection_changeFrame (d : Derivation K F F) (A G : Matrix n n F)
    (hG : IsUnit G.det) :
    (G⁻¹ * (A * G) + G⁻¹ * G.map d).trace = A.trace + G.det⁻¹ * d G.det := by
  have hTrace : (G⁻¹ * (A * G)).trace = A.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one]
  rw [Matrix.trace_add, hTrace, derivation_det_eq_mul_trace d G hG, ← mul_assoc,
    inv_mul_cancel₀ hG.ne_zero, one_mul]

/-- The gauge term of the traced connection is the evaluation of the
same logarithmic differential used in the Cartier Chern cocycle. -/
theorem determinantConnection_changeFrame_dLog {k : Type*} [Field k] [Algebra k F]
    (d : Derivation k F F) (A G : Matrix n n F) (u : Fˣ) (hu : (u : F) = G.det) :
    (G⁻¹ * (A * G) + G⁻¹ * G.map d).trace =
      A.trace + d.liftKaehlerDifferential (unitDLog k u) := by
  have hG : IsUnit G.det := hu ▸ u.isUnit
  rw [determinantConnection_changeFrame d A G hG, unitDLog, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, Units.val_inv_eq_inv_val, hu]

end

end Uniruledness.AbelianCover

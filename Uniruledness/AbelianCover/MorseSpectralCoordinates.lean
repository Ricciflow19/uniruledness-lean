import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Normalize the nonzero eigenvalues of a real symmetric quadratic form. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The negative eigenvalue indices of a real symmetric matrix. -/
def morseNegativeEigenvalue (Q : Matrix I I ℝ) (hQ : Q.IsSymm) (i : I) : Prop :=
  (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0

instance morseNegativeEigenvalue_decidable (Q : Matrix I I ℝ) (hQ : Q.IsSymm) :
    DecidablePred (morseNegativeEigenvalue Q hQ) := fun i => by
  unfold morseNegativeEigenvalue
  infer_instance

set_option maxHeartbeats 2900000 in
/-- In linear coordinates a nonsingular real symmetric form is the
signed sum of squares determined by its negative eigenspace. -/
theorem exists_morseSpectralCoordinates_with_signature
    (Q : Matrix I I ℝ) (hQ : Q.IsSymm) (hDet : IsUnit Q.det) :
    ∃ L : (I → ℝ) ≃L[ℝ] (I → ℝ), ∀ x,
      x ⬝ᵥ (Q *ᵥ x) = ∑ i, if morseNegativeEigenvalue Q hQ i then -(L x i ^ 2) else L x i ^ 2 := by
  classical
  let hHerm : Q.IsHermitian := isHermitian_iff_isSymm.mpr hQ
  let eig := hHerm.eigenvalues
  let U : Matrix I I ℝ := hHerm.eigenvectorUnitary
  let s (i : I) := Real.sqrt |eig i|
  have hDiag : Q = U * diagonal eig * Uᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using hHerm.spectral_theorem
  have hEig (i : I) : eig i ≠ 0 := by
    have hd := hDet.ne_zero
    rw [hHerm.det_eq_prod_eigenvalues] at hd
    exact fun h => hd (Finset.prod_eq_zero (Finset.mem_univ i) h)
  have hs (i : I) : 0 < s i := Real.sqrt_pos.mpr (abs_pos.mpr (hEig i))
  have hU : IsUnit Uᵀ.det := by
    rw [det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det U).mp (Unitary.isUnit_coe (U := hHerm.eigenvectorUnitary))
  have hS : IsUnit (diagonal s).det := by
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hs i).ne')
  let D := diagonal s * Uᵀ
  have hD : IsUnit D.det := by simp only [D, det_mul]; exact hS.mul hU
  let L := (D.toLinearEquiv (Pi.basisFun ℝ I) hD).toContinuousLinearEquiv
  have hL (x : I → ℝ) : L x = D *ᵥ x := by
    change Matrix.toLin (Pi.basisFun ℝ I) (Pi.basisFun ℝ I) D x = _
    rw [Matrix.toLin_eq_toLin']
    rfl
  refine ⟨L, ?_⟩
  intro x
  have hStar : x ᵥ* U = Uᵀ *ᵥ x := by
    simpa only [transpose_transpose] using Matrix.vecMul_transpose Uᵀ x
  conv_lhs => rw [hDiag]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x U, hStar]
  simp only [hL, D, ← mulVec_mulVec, mulVec_diagonal, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  unfold morseNegativeEigenvalue
  have hSq : s i ^ 2 = |eig i| := Real.sq_sqrt (abs_nonneg _)
  by_cases hi : eig i < 0
  · rw [ite_eq_left hi, mul_pow, hSq, abs_of_neg hi]
    ring
  · rw [ite_eq_right hi, mul_pow, hSq, abs_of_nonneg (le_of_not_gt hi)]
    ring

/-- The quadratic form admits a signed square decomposition. -/
theorem exists_morseSpectralCoordinates (Q : Matrix I I ℝ) (hQ : Q.IsSymm) (hDet : IsUnit Q.det) :
    ∃ (negative : I → Prop) (_ : DecidablePred negative) (L : (I → ℝ) ≃L[ℝ] (I → ℝ)),
      ∀ x, x ⬝ᵥ (Q *ᵥ x) = ∑ i, if negative i then -(L x i ^ 2) else L x i ^ 2 := by
  obtain ⟨L, hL⟩ := exists_morseSpectralCoordinates_with_signature Q hQ hDet
  exact ⟨morseNegativeEigenvalue Q hQ, morseNegativeEigenvalue_decidable Q hQ, L, hL⟩

end

end Uniruledness.AbelianCover

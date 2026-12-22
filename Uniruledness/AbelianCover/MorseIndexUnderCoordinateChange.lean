import Uniruledness.AbelianCover.ProperMorseCriticalValuesOrderedByIndex
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-! The spectral definition of Morse index agrees with
the signature of the Hessian as a quadratic form. -/

namespace Uniruledness.AbelianCover

open Matrix Set
open scoped ContDiff

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

private theorem matrix_toQuadraticForm_apply (A : Matrix I I ℝ) (v : I → ℝ) :
    A.toQuadraticForm' v = v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']

/-- The negative signature of a nonsingular symmetric
matrix is the number of its negative eigenvalues. -/
theorem morse_negative_signature_eq_card
    (A : Matrix I I ℝ) (hA : A.IsSymm) (hDet : IsUnit A.det) :
    sigNeg A.toQuadraticForm' = Nat.card {i : I // morseNegativeEigenvalue A hA i} := by
  classical
  obtain ⟨L, hL⟩ := exists_morseSpectralCoordinates_with_signature A hA hDet
  let w (i : I) : ℝ := if morseNegativeEigenvalue A hA i then -1 else 1
  have hIso : A.toQuadraticForm'.Equivalent (QuadraticMap.weightedSumSquares ℝ w) := by
    refine ⟨⟨L.toLinearEquiv, ?_⟩⟩
    intro v
    rw [matrix_toQuadraticForm_apply, hL, QuadraticMap.weightedSumSquares_apply]
    apply Finset.sum_congr rfl
    intro i _
    change w i * (L v i * L v i) = _
    by_cases hi : morseNegativeEigenvalue A hA i <;> simp [w, hi, pow_two]
  rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hIso]
  change {i | w i < 0}.ncard = {i | morseNegativeEigenvalue A hA i}.ncard
  congr 1
  ext i
  change w i < 0 ↔ morseNegativeEigenvalue A hA i
  by_cases hi : morseNegativeEigenvalue A hA i <;> simp [w, hi]

/-- A nonsingular symmetric matrix whose quadratic form is
linearly equivalent to signed squares has the corresponding
spectral index. The two families of coordinates may have
different index types. -/
theorem morse_negative_eigenvalue_card_of_diagonal_coordinates
    (A : Matrix I I ℝ) (hA : A.IsSymm) (hDet : IsUnit A.det)
    (w : J → ℝ) (L : (I → ℝ) ≃ₗ[ℝ] (J → ℝ))
    (h : ∀ v, v ⬝ᵥ (A *ᵥ v) = ∑ j, w j * (L v j)^2) :
    Nat.card {i : I // morseNegativeEigenvalue A hA i} = {j | w j < 0}.ncard := by
  rw [← morse_negative_signature_eq_card A hA hDet]
  apply QuadraticForm.sigNeg_of_equiv_weightedSumSquares
  refine ⟨⟨L, ?_⟩⟩
  intro v
  rw [matrix_toQuadraticForm_apply, h, QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro j _
  change w j * (L v j * L v j) = _
  ring

end

end Uniruledness.AbelianCover

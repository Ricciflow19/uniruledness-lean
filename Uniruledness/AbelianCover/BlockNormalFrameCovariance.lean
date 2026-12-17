import Uniruledness.AbelianCover.BlockNormalFrameChange

/-! Covariance of the normal frame under a horizontal basis change. -/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ContDiff MatrixOrder Norms.L2Operator

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A basis change on the horizontal coordinates extended by the
identity on the vertical coordinates. -/
def horizontalCoordinateMatrix (U : Matrix I I ℝ) : Matrix (I ⊕ J) (I ⊕ J) ℝ :=
  fromBlocks U 0 0 1

theorem horizontalCoordinateMatrix_mulVec (U : Matrix I I ℝ) (x : I ⊕ J → ℝ) :
    horizontalCoordinateMatrix U *ᵥ x =
      Sum.elim (U *ᵥ (x ∘ Sum.inl)) (x ∘ Sum.inr) := by
  simp [horizontalCoordinateMatrix, fromBlocks_mulVec]

private theorem horizontalCoordinateMatrix_conjTranspose (U : Matrix I I ℝ) :
    (horizontalCoordinateMatrix (J := J) U)ᴴ = horizontalCoordinateMatrix Uᴴ := by
  ext (i | i) (j | j) <;> simp [horizontalCoordinateMatrix, fromBlocks, conjTranspose_apply, Matrix.one_apply, eq_comm]

/-- Pulling the full metric matrix back along a horizontal basis
change conjugates only its horizontal and mixed blocks. -/
theorem horizontalCoordinateMatrix_pullback (U A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) :
    (horizontalCoordinateMatrix U)ᴴ * fromBlocks A B Bᴴ C * horizontalCoordinateMatrix U =
      fromBlocks (Uᴴ * A * U) (Uᴴ * B) ((Uᴴ * B)ᴴ) C := by
  rw [horizontalCoordinateMatrix_conjTranspose]
  simp [horizontalCoordinateMatrix, fromBlocks_multiply, conjTranspose_mul]

/-- Compute the normalized normal graph after changing horizontal
coordinates and then convert it back to the original basis. -/
theorem blockMetricOrthonormalFrame_covariant_horizontal (U A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hU : IsUnit U) (hA : IsUnit A.det) (v : J → ℝ) :
    let R := horizontalCoordinateMatrix (J := J) U
    let P := Rᴴ * fromBlocks A B Bᴴ C * R
    R *ᵥ blockMetricOrthonormalFrame P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₂ v =
      blockMetricOrthonormalFrame A B C v := by
  dsimp only
  rw [horizontalCoordinateMatrix_pullback, horizontalCoordinateMatrix_mulVec]
  exact blockMetricOrthonormalFrame_change_horizontal U A B C hU hA v

end

end Uniruledness.AbelianCover

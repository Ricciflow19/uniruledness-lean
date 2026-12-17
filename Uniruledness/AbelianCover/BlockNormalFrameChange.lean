import Uniruledness.AbelianCover.BlockMetricNormalGraph

/-! A change of horizontal coordinates leaves the normalized normal frame unchanged. -/

namespace Uniruledness.AbelianCover

open Function Matrix
open scoped ContDiff MatrixOrder Norms.L2Operator

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem horizontal_inverseBlock_mul
    (U A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (hU : IsUnit U) (hA : IsUnit A.det) :
    U * ((Uᴴ * A * U)⁻¹ * (Uᴴ * B)) = A⁻¹ * B := by
  have hUA := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hB : (Uᴴ * A * U) * (U⁻¹ * (A⁻¹ * B)) = Uᴴ * B := by
    rw [Matrix.mul_assoc (Uᴴ * A) U, Matrix.mul_nonsing_inv_cancel_left U _ hUA,
      Matrix.mul_assoc Uᴴ A, Matrix.mul_nonsing_inv_cancel_left A B hA]
  have hDet : IsUnit (Uᴴ * A * U).det := by
    have h := (Matrix.isUnit_iff_isUnit_det (Uᴴ)).mp hU.star
    simpa only [Matrix.det_mul] using (h.mul hA).mul hUA
  rw [← hB, Matrix.nonsing_inv_mul_cancel_left _ _ hDet,
    Matrix.mul_nonsing_inv_cancel_left U _ hUA]

/-- The Gram matrix of the orthogonal normal complement is independent
of an invertible change of horizontal coordinates. -/
theorem blockMetricNormalGram_change_horizontal (U A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hU : IsUnit U) (hA : IsUnit A.det) :
    blockMetricNormalGram (Uᴴ * A * U) (Uᴴ * B) C = blockMetricNormalGram A B C := by
  unfold blockMetricNormalGram
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc _ _ (Uᴴ * B),
    Matrix.mul_assoc Bᴴ U, horizontal_inverseBlock_mul U A B hU hA, Matrix.mul_assoc]

/-- Convert the horizontal components of the normalized normal frame
back through the chosen horizontal change of basis. The original
horizontal and vertical components are recovered together. -/
theorem blockMetricOrthonormalFrame_change_horizontal (U A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hU : IsUnit U) (hA : IsUnit A.det) (v : J → ℝ) :
    let w := blockMetricOrthonormalFrame (Uᴴ * A * U) (Uᴴ * B) C v
    Sum.elim (U *ᵥ (w ∘ Sum.inl)) (w ∘ Sum.inr) = blockMetricOrthonormalFrame A B C v := by
  have hG := blockMetricNormalGram_change_horizontal U A B C hU hA
  let z := gramNormalization (blockMetricNormalGram A B C) *ᵥ v
  unfold blockMetricOrthonormalFrame
  rw [hG]
  change Sum.elim (U *ᵥ (-(((Uᴴ * A * U)⁻¹ * (Uᴴ * B)) *ᵥ z))) z =
    Sum.elim (-((A⁻¹ * B) *ᵥ z)) z
  rw [mulVec_neg, mulVec_mulVec, horizontal_inverseBlock_mul U A B hU hA]

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.OrthonormalProjectionFrameCoordinates

/-! Orthonormalizing two independent Euclidean frames preserves an
orthogonal coordinate transition between them. -/

namespace Uniruledness.AbelianCover

open Matrix Function Module Set Topology
open scoped InnerProductSpace Norms.L2Operator

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J]

private def frameMatrixChange (v : J → E) (M : Matrix J J ℝ) : J → E :=
  fun j => ∑ i, M i j • v i

private theorem frameMatrixChange_mul (v : J → E) (M N : Matrix J J ℝ) :
    frameMatrixChange (frameMatrixChange v M) N = frameMatrixChange v (M * N) := by
  funext j
  simp only [frameMatrixChange, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem gram_frameMatrixChange (v : J → E) (M : Matrix J J ℝ) :
    Matrix.gram ℝ (frameMatrixChange v M) = Mᴴ * Matrix.gram ℝ v * M := by
  ext i j
  change ⟪∑ k, M k i • v k, ∑ k, M k j • v k⟫_ℝ = _
  rw [← Matrix.star_dotProduct_gram_mulVec, mul_assoc]
  simp only [dotProduct, Pi.star_apply, mulVec, Matrix.mul_apply, conjTranspose_apply]

private def operatorColumns (T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) : Matrix J J ℝ :=
  Matrix.of fun i j => T (EuclideanSpace.single j 1) i

private theorem operatorColumns_orthogonal {T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J}
    (hT : Isometry T) : operatorColumns T * (operatorColumns T)ᴴ = 1 := by
  let L : EuclideanSpace ℝ J →ₗᵢ[ℝ] EuclideanSpace ℝ J := ⟨T.toLinearMap,
    hT.norm_map_of_map_zero (map_zero T)⟩
  let B := EuclideanSpace.basisFun J ℝ
  have hO := B.orthonormal.comp_linearIsometry L
  have h := Matrix.gram_eq_conjTranspose_mul B (L ∘ B)
  change Matrix.gram ℝ (L ∘ B) = _ at h
  have hM : Matrix.of (fun i j => B.repr ((L ∘ B) j) i) = operatorColumns T := by
    ext i j
    simp [B, L, operatorColumns, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rw [hM, Matrix.gram_eq_one_iff_orthonormal.mpr hO] at h
  exact mul_eq_one_comm.mp h.symm

/-- A Euclidean isometry used as a frame transition commutes with
positive Gram normalization. -/
theorem gramNormalizeFrame_transformOrthonormalFrame {v : J → E} (hv : LinearIndependent ℝ v)
    {T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J} (hT : Isometry T) :
    gramNormalizeFrame (transformOrthonormalFrame v T) = transformOrthonormalFrame (gramNormalizeFrame v) T := by
  let M := operatorColumns T
  let G := Matrix.gram ℝ v
  change frameMatrixChange (frameMatrixChange v M)
    (gramNormalization (Matrix.gram ℝ (frameMatrixChange v M))) =
    frameMatrixChange (frameMatrixChange v (gramNormalization G)) M
  rw [gram_frameMatrixChange, frameMatrixChange_mul, frameMatrixChange_mul,
    gramNormalization_unitary_conjugation G M (Matrix.posDef_gram_of_linearIndependent hv) (operatorColumns_orthogonal hT)]
  congr 1
  rw [← mul_assoc M, ← mul_assoc M, operatorColumns_orthogonal hT, one_mul]

/-- Applying a real linear map to the columns preserves their given
Euclidean coordinate transition. -/
theorem map_transformOrthonormalFrame {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (v : J → E) (T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J) :
    (fun j => L (transformOrthonormalFrame v T j)) =
      fun j => ∑ i, (T (EuclideanSpace.single j 1)) i • L (v i) := by
  funext j
  simp only [transformOrthonormalFrame, map_sum, map_smul]

end

end Uniruledness.AbelianCover

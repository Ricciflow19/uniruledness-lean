import Uniruledness.AbelianCover.SmoothGramNormalization
import Uniruledness.AbelianCover.CoordinateMetricRegularity

/-! Orthogonal framing of the normal complement of a coordinate plane. -/

namespace Uniruledness.AbelianCover

open Function Matrix Set
open scoped ContDiff MatrixOrder Norms.L2Operator Topology

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The orthogonal lift of a vertical vector for a positive block metric,
before normalizing its Gram form. -/
def blockMetricNormalGraph (A : Matrix I I ℝ) (B : Matrix I J ℝ) (v : J → ℝ) : I ⊕ J → ℝ :=
  Sum.elim (-((A⁻¹ * B) *ᵥ v)) v

/-- The Gram form of the normal graph is the Schur complement of the
horizontal block. -/
def blockMetricNormalGram (A : Matrix I I ℝ) (B : Matrix I J ℝ) (C : Matrix J J ℝ) : Matrix J J ℝ :=
  C - Bᴴ * A⁻¹ * B

omit [DecidableEq J] in
private theorem blockMetric_mulVec_normalGraph (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hA : IsUnit A.det) (v : J → ℝ) :
    fromBlocks A B Bᴴ C *ᵥ blockMetricNormalGraph A B v =
      Sum.elim (0 : I → ℝ) (blockMetricNormalGram A B C *ᵥ v) := by
  rw [fromBlocks_mulVec]
  have hLeft : A * (A⁻¹ * B) = B := Matrix.mul_nonsing_inv_cancel_left A B hA
  change Sum.elim (A *ᵥ (-((A⁻¹ * B) *ᵥ v)) + B *ᵥ v)
      (Bᴴ *ᵥ (-((A⁻¹ * B) *ᵥ v)) + C *ᵥ v) = _
  rw [mulVec_neg, mulVec_neg, mulVec_mulVec, mulVec_mulVec, hLeft, neg_add_cancel, blockMetricNormalGram,
    sub_mulVec, Matrix.mul_assoc, sub_eq_add_neg, add_comm (C *ᵥ v)]

/-- Pairing two vectors in the normal graph evaluates its Schur
complement on their vertical coordinates. -/
theorem blockMetricNormalGraph_pairing (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hA : IsUnit A.det) (v w : J → ℝ) :
    blockMetricNormalGraph A B v ⬝ᵥ (fromBlocks A B Bᴴ C *ᵥ blockMetricNormalGraph A B w) =
      v ⬝ᵥ (blockMetricNormalGram A B C *ᵥ w) := by
  rw [blockMetric_mulVec_normalGraph A B C hA, blockMetricNormalGraph,
    sumElim_dotProduct_sumElim, dotProduct_zero, zero_add]

/-- The normal graph is orthogonal to the horizontal coordinate plane. -/
theorem blockMetricNormalGraph_orthogonal (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hA : IsUnit A.det) (u : I → ℝ) (v : J → ℝ) :
    Sum.elim u (0 : J → ℝ) ⬝ᵥ (fromBlocks A B Bᴴ C *ᵥ blockMetricNormalGraph A B v) = 0 := by
  rw [blockMetric_mulVec_normalGraph A B C hA, sumElim_dotProduct_sumElim,
    dotProduct_zero, zero_dotProduct, add_zero]

/-- A positive block metric induces a positive Gram form on its normal graph. -/
theorem blockMetricNormalGram_posDef (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hG : (fromBlocks A B Bᴴ C).PosDef) :
    (blockMetricNormalGram A B C).PosDef := by
  have hA : A.PosDef := hG.submatrix Sum.inl_injective
  have hC : C.PosDef := hG.submatrix Sum.inr_injective
  have hDet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (C - Bᴴ * A⁻¹ * B)ᴴ = C - Bᴴ * A⁻¹ * B
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hC.isHermitian.eq, hA.inv.isHermitian.eq]
    exact congrArg (fun D : Matrix J J ℝ => C - D) (Matrix.mul_assoc Bᴴ A⁻¹ B).symm
  · intro v hv
    have hGraph : blockMetricNormalGraph A B v ≠ 0 := by
      intro h
      exact hv (congrArg (fun x : I ⊕ J → ℝ => x ∘ Sum.inr) h)
    simpa only [star_trivial, blockMetricNormalGraph_pairing A B C hDet] using
      hG.dotProduct_mulVec_pos hGraph

/-- The normalized normal frame gives an orthonormal basis of the
orthogonal complement to the horizontal coordinate plane. -/
def blockMetricOrthonormalFrame (A : Matrix I I ℝ) (B : Matrix I J ℝ) (C : Matrix J J ℝ)
    (v : J → ℝ) : I ⊕ J → ℝ :=
  blockMetricNormalGraph A B (gramNormalization (blockMetricNormalGram A B C) *ᵥ v)

/-- The normal graph with its normalized vertical coordinates is
linear in the normal vector. -/
def blockMetricOrthonormalFrameCLM (A : Matrix I I ℝ) (B : Matrix I J ℝ) (C : Matrix J J ℝ) :
    (J → ℝ) →L[ℝ] (I ⊕ J → ℝ) :=
  (show (J → ℝ) →ₗ[ℝ] (I ⊕ J → ℝ) from
    { toFun := blockMetricOrthonormalFrame A B C
      map_add' := fun v w => by
        funext i
        cases i <;> simp [blockMetricOrthonormalFrame, blockMetricNormalGraph, mulVec_add, add_comm]
      map_smul' := fun c v => by
        funext i
        cases i <;> simp [blockMetricOrthonormalFrame, blockMetricNormalGraph, mulVec_smul] }).toContinuousLinearMap

theorem blockMetricOrthonormalFrame_orthogonal (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hA : IsUnit A.det) (u : I → ℝ) (v : J → ℝ) :
    Sum.elim u (0 : J → ℝ) ⬝ᵥ (fromBlocks A B Bᴴ C *ᵥ blockMetricOrthonormalFrame A B C v) = 0 :=
  blockMetricNormalGraph_orthogonal A B C hA _ _

theorem blockMetricOrthonormalFrame_pairing (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (C : Matrix J J ℝ) (hG : (fromBlocks A B Bᴴ C).PosDef) (v w : J → ℝ) :
    blockMetricOrthonormalFrame A B C v ⬝ᵥ (fromBlocks A B Bᴴ C *ᵥ blockMetricOrthonormalFrame A B C w) =
      v ⬝ᵥ w := by
  have hA : A.PosDef := hG.submatrix Sum.inl_injective
  have hDet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  let S := blockMetricNormalGram A B C
  let N := gramNormalization S
  have hGram : Nᴴ * S * N = 1 := gramNormalization_orthonormal S (blockMetricNormalGram_posDef A B C hG)
  rw [blockMetricOrthonormalFrame, blockMetricOrthonormalFrame, blockMetricNormalGraph_pairing A B C hDet]
  change (N *ᵥ v) ⬝ᵥ (S *ᵥ (N *ᵥ w)) = v ⬝ᵥ w
  have hVec : (N *ᵥ v) = v ᵥ* Nᴴ := by rw [conjTranspose_eq_transpose_of_trivial]; exact (vecMul_transpose _ _).symm
  rw [hVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hGram, one_mulVec]

/-- A positive Gram matrix has positive definite inverse square root. -/
theorem gramNormalization_posDef (G : Matrix J J ℝ) (hG : G.PosDef) :
    (gramNormalization G).PosDef := by
  have hP : (gramNormalization G).PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have hN : IsUnit (gramNormalization G) :=
    (CFC.isUnit_sqrt_iff G⁻¹ hG.inv.posSemidef.nonneg).mpr hG.inv.isUnit
  exact hP.posDef_iff_isUnit.mpr hN

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 4000000 in
/-- Normal frames obtained from smooth positive block metrics are
smooth in the parameter, in both their horizontal and vertical components. -/
theorem blockMetricOrthonormalFrame_contDiffAt
    (A : X → Matrix I I ℝ) (B : X → Matrix I J ℝ) (C : X → Matrix J J ℝ) (x : X)
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x)
    (hB : ∀ i j, ContDiffAt ℝ ∞ (fun y => B y i j) x)
    (hC : ∀ i j, ContDiffAt ℝ ∞ (fun y => C y i j) x)
    (hG : ∀ᶠ y in 𝓝 x, (fromBlocks (A y) (B y) (B y)ᴴ (C y)).PosDef)
    (v : J → ℝ) (i : I ⊕ J) :
    ContDiffAt ℝ ∞ (fun y => blockMetricOrthonormalFrame (A y) (B y) (C y) v i) x := by
  have hA₀ : (A x).PosDef := hG.self_of_nhds.submatrix Sum.inl_injective
  have hDet := (Matrix.isUnit_iff_isUnit_det (A x)).mp hA₀.isUnit
  have hI (i j : I) : ContDiffAt ℝ ∞ (fun y => (A y)⁻¹ i j) x :=
    coordinateMatrixInverse_contDiffAt hA hDet i j
  let S (y : X) := blockMetricNormalGram (A y) (B y) (C y)
  let Q (y : X) := (A y)⁻¹ * B y
  have hQ (i : I) (j : J) : ContDiffAt ℝ ∞ (fun y => Q y i j) x := by
    simp only [Q, Matrix.mul_apply]
    exact ContDiffAt.sum (fun k _ => (hI i k).mul (hB k j))
  have hS (i j : J) : ContDiffAt ℝ ∞ (fun y => S y i j) x := by
    change ContDiffAt ℝ ∞ (fun y => (C y - (B y)ᴴ * (A y)⁻¹ * B y) i j) x
    simp only [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
    exact (hC i j).sub (ContDiffAt.sum fun k _ => (hB k i).mul (hQ k j))
  have hS₀ : ∀ᶠ y in 𝓝 x, (S y).PosDef := hG.mono fun y hy =>
    blockMetricNormalGram_posDef (A y) (B y) (C y) hy
  have hN := gramNormalization_contDiffAt_family S x hS hS₀
  have hV (j : J) : ContDiffAt ℝ ∞ (fun y => (gramNormalization (S y) *ᵥ v) j) x := by
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun k _ => (l2Matrix_entry_contDiffAt _ x hN j k).mul contDiffAt_const
  cases i with
  | inl j =>
    change ContDiffAt ℝ ∞ (fun y => -((Q y *ᵥ (gramNormalization (S y) *ᵥ v)) j)) x
    apply ContDiffAt.neg
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun k _ => (hQ j k).mul (hV k)
  | inr j => exact hV j

end

end Uniruledness.AbelianCover

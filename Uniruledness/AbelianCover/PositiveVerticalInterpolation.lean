import Uniruledness.AbelianCover.BlockMetricNormalGraph

/-! Positive vertical matrices satisfy the interpolation condition for tube comparison. -/

namespace Uniruledness.AbelianCover

open Function Matrix Set
open scoped ContDiff MatrixOrder Norms.L2Operator

noncomputable section

variable {J V : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every convex combination of the identity and a positive definite
matrix is again positive definite. -/
theorem matrixPosDef_interpolate_identity (P : Matrix J J ℝ) (hP : P.PosDef)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((1 - s) • (1 : Matrix J J ℝ) + s • P).PosDef := by
  by_cases h₀ : s = 0
  · simpa [h₀] using (Matrix.PosDef.one : (1 : Matrix J J ℝ).PosDef)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact (isHermitian_one.smul (by simp [IsSelfAdjoint])).add (hP.isHermitian.smul (by simp [IsSelfAdjoint]))
  · intro v hv
    rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs.2) (Matrix.PosDef.one.dotProduct_mulVec_pos hv).le)
      (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h₀)) (hP.dotProduct_mulVec_pos hv))

/-- An endomorphism represented in a fixed basis by a positive
matrix satisfies the injectivity condition on a tubular interpolation. -/
theorem injective_interpolatedVertical_of_posDef
    (b : (J → ℝ) ≃L[ℝ] V) (P : Matrix J J ℝ) (hP : P.PosDef)
    (B : V →L[ℝ] V) (hB : ∀ v, B v = b (P *ᵥ b.symm v))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (fun v : V => (1 - s) • v + s • B v) := by
  have hApply (v : V) :
      (1 - s) • v + s • B v = b (((1 - s) • (1 : Matrix J J ℝ) + s • P) *ᵥ b.symm v) := by
    rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, map_add, map_smul, map_smul, b.apply_symm_apply, hB]
  intro v w h
  change (1 - s) • v + s • B v = (1 - s) • w + s • B w at h
  rw [hApply, hApply] at h
  exact b.symm.injective ((matrixPosDef_interpolate_identity P hP hs).mulVec_injective (b.injective h))

end

end Uniruledness.AbelianCover

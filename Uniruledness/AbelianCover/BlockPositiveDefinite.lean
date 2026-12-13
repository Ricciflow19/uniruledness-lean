import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Positive definiteness of block-diagonal matrices. -/

namespace Uniruledness.AbelianCover

open Matrix

variable {I J R : Type*} [Fintype I] [Fintype J]
  [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- The direct sum of two positive definite matrices is positive definite. -/
theorem fromBlocks_zero_posDef {A : Matrix I I R} {B : Matrix J J R}
    (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · rw [Matrix.isHermitian_fromBlocks_iff]
    simp [hA.isHermitian, hB.isHermitian]
  let u := x ∘ Sum.inl
  let v := x ∘ Sum.inr
  have hX : x = Sum.elim u v := (Sum.elim_comp_inl_inr x).symm
  have hStar : star (Sum.elim u v) = Sum.elim (star u) (star v) := by
    funext k
    cases k <;> rfl
  rw [hX, hStar, Matrix.fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hx
      rw [hX, hu, hv]
      funext k
      cases k <;> rfl
    rw [hu, star_zero, zero_dotProduct, zero_add]
    exact hB.dotProduct_mulVec_pos hv
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos hu) (hB.posSemidef.dotProduct_mulVec_nonneg v)

end Uniruledness.AbelianCover

import Mathlib.Analysis.Matrix.Order

/-!
# Gram square roots commute with orthogonal changes of frame
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped MatrixOrder

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The positive square root of a Gram matrix is equivariant under a
unitary change of coordinates. In particular, this applies to real
orthogonal changes between the exceptional-wall framings. -/
theorem gram_sqrt_unitary_conjugation (G U : Matrix n n ℝ) (hG : G.PosSemidef)
    (hU : U * Uᴴ = 1) :
    CFC.sqrt (Uᴴ * G * U) = Uᴴ * CFC.sqrt G * U := by
  have hPos : (Uᴴ * G * U).PosSemidef := hG.conjTranspose_mul_mul_same U
  have hSqrt : (CFC.sqrt G).PosSemidef := (CFC.sqrt_nonneg G).posSemidef
  have hCandidate : (Uᴴ * CFC.sqrt G * U).PosSemidef := hSqrt.conjTranspose_mul_mul_same U
  have hSquare : CFC.sqrt G * CFC.sqrt G = G := by
    rw [← sq, CFC.sq_sqrt] <;> exact hG.nonneg
  have hSq : (Uᴴ * CFC.sqrt G * U) * (Uᴴ * CFC.sqrt G * U) = Uᴴ * G * U := by
    calc
      _ = Uᴴ * CFC.sqrt G * (U * Uᴴ) * CFC.sqrt G * U := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_assoc Uᴴ, hSquare]
  apply (CFC.sqrt_eq_iff _ _ hPos.nonneg hCandidate.nonneg).mpr
  first | exact hSq | exact hSq.symm

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order

/-!
# Gram square roots commute with orthogonal changes of frame
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped MatrixOrder Norms.L2Operator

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
  have hSquare : CFC.sqrt G * CFC.sqrt G = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  have hSq : (Uᴴ * CFC.sqrt G * U) * (Uᴴ * CFC.sqrt G * U) = Uᴴ * G * U := by
    calc
      _ = Uᴴ * CFC.sqrt G * (U * Uᴴ) * CFC.sqrt G * U := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_assoc Uᴴ, hSquare]
  exact (CFC.sqrt_eq_iff _ _ hPos.nonneg hCandidate.nonneg).mpr hSq

/-- Positive matrix square roots vary continuously with the Gram
matrix. -/
theorem gram_sqrt_continuousOn :
    ContinuousOn (CFC.sqrt : Matrix n n ℝ → Matrix n n ℝ) {A | A.PosSemidef} := by
  have hC : ContinuousOn (fun A : Matrix n n ℝ => cfc NNReal.sqrt A) {A | A.PosSemidef} :=
    ContinuousOn.cfc_nnreal_of_mem_nhdsSet NNReal.sqrt Filter.univ_mem continuous_id.continuousOn
      (fun _ hA => hA.nonneg) NNReal.continuous_sqrt.continuousOn
  exact hC.congr (fun _ _ => CFC.sqrt_eq_cfc)

end

end Uniruledness.AbelianCover

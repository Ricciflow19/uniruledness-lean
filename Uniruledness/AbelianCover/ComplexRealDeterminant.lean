import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The real determinant of complex multiplication
-/

namespace Uniruledness.AbelianCover

/-- The algebra norm from the complex numbers to the reals is the squared complex norm. -/
theorem complex_algebraNorm_eq_normSq (z : ℂ) : Algebra.norm ℝ z = Complex.normSq z := by
  change Algebra.norm ℝ z = z.re * z.re + z.im * z.im
  rw [Algebra.norm_eq_matrix_det Complex.basisOneI z, Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, Complex.coe_basisOneI_repr, Complex.mul_re, Complex.mul_im]

end Uniruledness.AbelianCover

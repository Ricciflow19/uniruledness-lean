import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# Local curvature of a Hermitian metric determinant
-/

namespace Uniruledness.AbelianCover

open Complex Matrix
open scoped BigOperators Matrix

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The real determinant density changes by the squared modulus of
the frame determinant. -/
theorem hermitianDeterminantDensity_change (H A : Matrix I I ℂ) :
    (Aᴴ * H * A).det.re = H.det.re * Complex.normSq A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have h : star A.det * A.det = (Complex.normSq A.det : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.normSq] <;> ring
  rw [mul_assoc, mul_comm H.det A.det, ← mul_assoc, h]
  simp [Complex.mul_re, mul_comm]

private theorem analyticAt_matrix_det {A : E → Matrix I I ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) : AnalyticAt ℂ (fun y => (A y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => h (σ i) i))

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant potential gives the same curvature form in
every pair of local frames related by a holomorphic invertible
matrix. -/
theorem hermitianDeterminantCurvature_change
    {H A : E → Matrix I I ℂ} {x : E}
    (hH : ContDiffAt ℝ 2 (fun y => (H y).det.re) x) (hH₀ : 0 < (H x).det.re)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) (hA₀ : (A x).det ≠ 0) :
    extDeriv (complexPotentialOneForm (fun y => Real.log ((A y)ᴴ * H y * A y).det.re)) x =
      extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x := by
  simp_rw [hermitianDeterminantDensity_change]
  exact hermitianCurvature_eq_of_holomorphic_frame_change hH hH₀ (analyticAt_matrix_det hA) hA₀

end

end Uniruledness.AbelianCover

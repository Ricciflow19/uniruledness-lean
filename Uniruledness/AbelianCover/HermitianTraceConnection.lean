import Uniruledness.AbelianCover.AnalyticDeterminantDerivative
import Uniruledness.AbelianCover.HermitianMatrixPartial

/-!
# The complex determinant connection as a matrix trace
-/

namespace Uniruledness.AbelianCover

open Complex Filter
open scoped Matrix Topology

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

set_option maxHeartbeats 8500000 in
/-- In a real direction the relative trace of the derivative of a
Hermitian matrix is a real complex number. -/
theorem hermitianRelativeTrace_ofReal_re (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) :
    ((((H x)⁻¹ * hermitianDerivativeMatrix H x v).trace.re : ℝ) : ℂ) =
      ((H x)⁻¹ * hermitianDerivativeMatrix H x v).trace := by
  let A := (H x)⁻¹
  let D := hermitianDerivativeMatrix H x v
  have hA : A.IsHermitian := hHerm.self_of_nhds.inv
  have hD : D.IsHermitian := hermitianDerivativeMatrix_isHermitian H x v hH hHerm
  have hSelf : star (A * D).trace = (A * D).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hD.eq, hA.eq, Matrix.trace_mul_comm]
  have hIm : (A * D).trace.im = 0 := by
    have h := congrArg Complex.im hSelf
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  change (((A * D).trace.re : ℝ) : ℂ) = (A * D).trace
  apply Complex.ext
  · exact Complex.ofReal_re _
  · rw [Complex.ofReal_im, hIm]

/-- The `(1,0)` directional differential computed from real derivatives. -/
def complexPotentialPartial (f : E → ℝ) (x v : E) : ℂ :=
  ((fderiv ℝ f x v : ℝ) - Complex.I * (fderiv ℝ f x (Complex.I • v) : ℝ)) / 2

set_option maxHeartbeats 10000000 in
/-- The connection of the determinant metric has coefficient
`∂ log det H = tr (H⁻¹ ∂H)`. -/
theorem complexPotentialPartial_logHermitianDeterminant (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) (h₀ : 0 < (H x).det.re) :
    complexPotentialPartial (fun y => Real.log (H y).det.re) x v =
      ((H x)⁻¹ * hermitianMatrixPartial H x v).trace := by
  rw [complexPotentialPartial, fderiv_realLogHermitianDeterminant_apply H x v hH hHerm.self_of_nhds h₀,
    fderiv_realLogHermitianDeterminant_apply H x (Complex.I • v) hH hHerm.self_of_nhds h₀]
  change (((((H x)⁻¹ * hermitianDerivativeMatrix H x v).trace.re : ℝ) : ℂ) - Complex.I *
    ((((H x)⁻¹ * hermitianDerivativeMatrix H x (Complex.I • v)).trace.re : ℝ) : ℂ)) / 2 = _
  rw [hermitianRelativeTrace_ofReal_re H x v hH hHerm,
    hermitianRelativeTrace_ofReal_re H x (Complex.I • v) hH hHerm,
    hermitianMatrixPartial, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_comm]

set_option maxHeartbeats 8000000 in
/-- The real potential one-form of the Hermitian determinant density
is twice the imaginary part of its complex trace connection. -/
theorem complexPotentialOneForm_logHermitianDeterminant_apply [IsScalarTower ℝ ℂ E]
    (H : E → Matrix I I ℂ) (x v : E)
    (hH : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x)
    (hHerm : ∀ᶠ y in 𝓝 x, (H y).IsHermitian) (h₀ : 0 < (H x).det.re) :
    complexPotentialOneForm (fun y => Real.log (H y).det.re) x (fun _ => v) =
      2 * ((H x)⁻¹ * hermitianMatrixPartial H x v).trace.im := by
  rw [← complexPotentialPartial_logHermitianDeterminant H x v hH hHerm h₀]
  change -fderiv ℝ (fun y => Real.log (H y).det.re) x (Complex.I • v) = _
  simp [complexPotentialPartial, Complex.div_im, Complex.mul_im, Complex.normSq] <;> ring

end

end Uniruledness.AbelianCover

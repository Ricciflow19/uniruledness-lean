import Uniruledness.AbelianCover.ComplexPositiveFormPullback
import Uniruledness.AbelianCover.KahlerDeterminantScalarWedge

/-!
# A positive Hermitian matrix gives a positive form on complex tangent lines
-/

namespace Uniruledness.AbelianCover

open Matrix
open scoped ComplexOrder Matrix Matrix.Norms.Elementwise

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The alternating form associated with a positive definite Hermitian
matrix is positive on every complex line. -/
theorem hermitianCoordinateTwoForm_positiveOnComplexLines (H : Matrix I I ℂ)
    (η : (I → ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (hH : H.PosDef)
    (hAssoc : ∀ j l : I, ∀ a d : ℂ, η ![Pi.single j a, Pi.single l d] = (star a * H j l * d).im) :
    PositiveOnComplexLines η := by
  intro v hv
  rw [hermitianCoordinateTwoForm_apply H η hAssoc, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, mul_comm Complex.I, Complex.mul_I_im]
  exact (Complex.pos_iff.mp (hH.dotProduct_mulVec_pos hv)).1

end

end Uniruledness.AbelianCover

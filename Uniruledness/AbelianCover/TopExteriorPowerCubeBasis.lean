import Mathlib.LinearAlgebra.TensorProduct.Associator
import Uniruledness.AbelianCover.TopExteriorPowerBasis

/-!
# A basis for the cubed canonical line
-/

namespace Uniruledness.AbelianCover

open Module
open scoped TensorProduct

noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The tensor cube of the wedge of a basis generates the tensor cube
of the top exterior power as a free rank-one module. -/
def topExteriorPowerCubeEquiv {n : ℕ} (b : Basis (Fin n) R M) :
    R ≃ₗ[R] (⋀[R]^n M) ⊗[R] ((⋀[R]^n M) ⊗[R] (⋀[R]^n M)) :=
  let e := topExteriorPowerEquiv b
  (TensorProduct.lid R R).symm.trans <|
    (TensorProduct.lid R (R ⊗[R] R)).symm.trans <|
      TensorProduct.congr e (TensorProduct.congr e e)

theorem topExteriorPowerCubeEquiv_apply_one {n : ℕ} (b : Basis (Fin n) R M) :
    topExteriorPowerCubeEquiv b 1 =
      exteriorPower.ιMulti R n b ⊗ₜ[R]
        (exteriorPower.ιMulti R n b ⊗ₜ[R] exteriorPower.ιMulti R n b) := by
  simp only [topExteriorPowerCubeEquiv, LinearEquiv.trans_apply,
    TensorProduct.lid_symm_apply, TensorProduct.congr_tmul, topExteriorPowerEquiv_apply_one]

end

end Uniruledness.AbelianCover

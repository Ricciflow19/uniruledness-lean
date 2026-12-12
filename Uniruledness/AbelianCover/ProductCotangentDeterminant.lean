import Mathlib.LinearAlgebra.Determinant
import Uniruledness.AbelianCover.ProductCotangent

/-!
# Canonical frame changes on affine products
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

noncomputable section

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem basis_product_toMatrix (e e' : Module.Basis ι R M) (f f' : Module.Basis κ R N) :
    (e.prod f).toMatrix (e'.prod f') = Matrix.fromBlocks (e.toMatrix e') 0 0 (f.toMatrix f') := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Module.Basis.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr,
      Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
      Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]

/-- The determinant of the change between two product bases is the
product of the two change-of-basis determinants. -/
theorem basis_product_det (e e' : Module.Basis ι R M) (f f' : Module.Basis κ R N) :
    (e.prod f).det (e'.prod f') = e.det e' * f.det f' := by
  rw [Module.Basis.det_apply, basis_product_toMatrix, Matrix.det_fromBlocks_zero₂₁,
    ← Module.Basis.det_apply, ← Module.Basis.det_apply]

universe u

variable (K A B C : Type u) [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A C] [Algebra B C]
  [IsScalarTower K A C] [IsScalarTower K B C] [Algebra.IsPushout K B A C]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the actual cotangent module of an affine product, the change
of canonical frames multiplies the determinants from the two factors. -/
theorem productCotangentBasis_det (e e' : Module.Basis ι C Ω[C⁄B]) (f f' : Module.Basis κ C Ω[C⁄A]) :
    (productCotangentBasis K A B C e f).det (productCotangentBasis K A B C e' f') =
      e.det e' * f.det f' := by
  let E := productCotangentEquiv K A B C
  change ((e.prod f).map E.symm).det ((e'.prod f').map E.symm) = _
  rw [Module.Basis.det_map]
  have h : E.symm.symm ∘ (⇑((e'.prod f').map E.symm)) = ⇑(e'.prod f') := by
    funext k
    change E (E.symm (e'.prod f' k)) = _
    exact E.apply_symm_apply _
  rw [h, basis_product_det]

/-- The same factorization holds for the canonical cube transitions. -/
theorem productCotangentBasis_det_cube
    (e e' : Module.Basis ι C Ω[C⁄B]) (f f' : Module.Basis κ C Ω[C⁄A]) :
    ((productCotangentBasis K A B C e f).det (productCotangentBasis K A B C e' f')) ^ 3 =
      (e.det e') ^ 3 * (f.det f') ^ 3 := by
  rw [productCotangentBasis_det, mul_pow]

end

end Uniruledness.AbelianCover

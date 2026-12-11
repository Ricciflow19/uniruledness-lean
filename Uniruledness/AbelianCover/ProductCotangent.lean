import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# The relative cotangent module of an affine product
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct

noncomputable section

universe u

variable (K A B C : Type u) [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A C] [Algebra B C]
  [IsScalarTower K A C] [IsScalarTower K B C] [Algebra.IsPushout K B A C]

/-- The map from absolute differentials on the product to the two
relative differential modules of its projections. -/
def productCotangentProjections : Ω[C⁄K] →ₗ[C] Ω[C⁄B] × Ω[C⁄A] :=
  (KaehlerDifferential.map K B C C).prod (KaehlerDifferential.map K A C C)

/-- Lift the differentials coming from the first factor back to the
absolute cotangent module. -/
def productCotangentSectionLeft : Ω[C⁄B] →ₗ[C] Ω[C⁄K] :=
  ((KaehlerDifferential.map K K A C).liftBaseChange C).comp
    (tensorKaehlerEquiv K B A C).symm.toLinearMap

/-- Lift the differentials coming from the second factor back to the
absolute cotangent module. -/
def productCotangentSectionRight : Ω[C⁄A] →ₗ[C] Ω[C⁄K] := by
  letI : Algebra.IsPushout K A B C := Algebra.IsPushout.symm inferInstance
  exact ((KaehlerDifferential.map K K B C).liftBaseChange C).comp
    (tensorKaehlerEquiv K A B C).symm.toLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem productCotangentSectionLeft_D (x : A) :
    productCotangentSectionLeft K A B C (D B C (algebraMap A C x)) = D K C (algebraMap A C x) := by
  let E := tensorKaehlerEquiv K B A C
  have h : E.symm (D B C (algebraMap A C x)) = (1 : C) ⊗ₜ[A] D K A x := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply, tensorKaehlerEquiv_tmul_D, one_smul]
  change (KaehlerDifferential.map K K A C).liftBaseChange C (E.symm (D B C (algebraMap A C x))) = _
  rw [h, LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

set_option backward.isDefEq.respectTransparency false in
theorem productCotangentSectionRight_D (x : B) :
    productCotangentSectionRight K A B C (D A C (algebraMap B C x)) = D K C (algebraMap B C x) := by
  letI : Algebra.IsPushout K A B C := Algebra.IsPushout.symm inferInstance
  let E := tensorKaehlerEquiv K A B C
  have h : E.symm (D A C (algebraMap B C x)) = (1 : C) ⊗ₜ[B] D K B x := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply, tensorKaehlerEquiv_tmul_D, one_smul]
  change (KaehlerDifferential.map K K B C).liftBaseChange C (E.symm (D A C (algebraMap B C x))) = _
  rw [h, LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Absolute cotangent maps on a pushout are determined by their values
on the differentials of the generators from the two factors. -/
theorem productCotangentLinearMap_ext {M : Type u} [AddCommGroup M] [Module C M]
    (f g : Ω[C⁄K] →ₗ[C] M)
    (hA : ∀ x : A, f (D K C (algebraMap A C x)) = g (D K C (algebraMap A C x)))
    (hB : ∀ x : B, f (D K C (algebraMap B C x)) = g (D K C (algebraMap B C x))) : f = g := by
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro c
  change f (D K C c) = g (D K C c)
  induction c using (inferInstance : Algebra.IsPushout K B A C).out.inductionOn with
  | smul b c ih =>
    change f (D K C (b • c)) = g (D K C (b • c))
    rw [Algebra.smul_def, Derivation.leibniz, map_add, map_add, map_smul, map_smul, map_smul,
      map_smul, ih, hB]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x => exact hA x

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative cotangent maps over the second factor are determined by
the differentials of the generators from the first factor. -/
theorem productRelativeCotangentLinearMap_ext {M : Type u} [AddCommGroup M] [Module C M]
    (f g : Ω[C⁄B] →ₗ[C] M)
    (hA : ∀ x : A, f (D B C (algebraMap A C x)) = g (D B C (algebraMap A C x))) : f = g := by
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro c
  change f (D B C c) = g (D B C c)
  induction c using (inferInstance : Algebra.IsPushout K B A C).out.inductionOn with
  | smul b c ih =>
    have hD : D B C (b • c) = (algebraMap B C b) • D B C c :=
      (Derivation.map_smul (D B C) b c).trans (IsScalarTower.algebraMap_smul C b _).symm
    rw [hD, map_smul, map_smul, ih]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x => exact hA x

end

end Uniruledness.AbelianCover

import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# The relative cotangent module of an affine product
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential TensorProduct

noncomputable section

universe u

variable (K A B C : Type u) [CommRing K] [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C] [Algebra A C] [Algebra B C]
  [IsScalarTower K A C] [IsScalarTower K B C] [hPushout : Algebra.IsPushout K B A C]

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
  letI : Module K M := Module.compHom M (algebraMap K C)
  letI : IsScalarTower K C M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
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
include hPushout in
/-- Relative cotangent maps over the second factor are determined by
the differentials of the generators from the first factor. -/
theorem productRelativeCotangentLinearMap_ext {M : Type u} [AddCommGroup M] [Module C M]
    (f g : Ω[C⁄B] →ₗ[C] M)
    (hA : ∀ x : A, f (D B C (algebraMap A C x)) = g (D B C (algebraMap A C x))) : f = g := by
  letI : Module B M := Module.compHom M (algebraMap B C)
  letI : IsScalarTower B C M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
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

set_option backward.isDefEq.respectTransparency false in
theorem productCotangentProjections_D_left (x : A) :
    productCotangentProjections K A B C (D K C (algebraMap A C x)) =
      (D B C (algebraMap A C x), 0) := by
  simp [productCotangentProjections, KaehlerDifferential.map_D, Derivation.map_algebraMap]

set_option backward.isDefEq.respectTransparency false in
theorem productCotangentProjections_D_right (x : B) :
    productCotangentProjections K A B C (D K C (algebraMap B C x)) =
      (0, D A C (algebraMap B C x)) := by
  simp [productCotangentProjections, KaehlerDifferential.map_D, Derivation.map_algebraMap]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The absolute cotangent module of an affine product is the product
of the two relative cotangent modules of its projections. -/
def productCotangentEquiv : Ω[C⁄K] ≃ₗ[C] Ω[C⁄B] × Ω[C⁄A] := by
  let F := productCotangentProjections K A B C
  let L := productCotangentSectionLeft K A B C
  let R := productCotangentSectionRight K A B C
  let G := L.coprod R
  have hLeft : G.comp F = LinearMap.id := by
    apply productCotangentLinearMap_ext K A B C
    · intro x
      change L (F (D K C (algebraMap A C x))).1 + R (F (D K C (algebraMap A C x))).2 = _
      rw [show F (D K C (algebraMap A C x)) = (D B C (algebraMap A C x), 0) from
        productCotangentProjections_D_left K A B C x]
      simpa [L, productCotangentSectionLeft_D]
    · intro x
      change L (F (D K C (algebraMap B C x))).1 + R (F (D K C (algebraMap B C x))).2 = _
      rw [show F (D K C (algebraMap B C x)) = (0, D A C (algebraMap B C x)) from
        productCotangentProjections_D_right K A B C x]
      simpa [R, productCotangentSectionRight_D]
  have hL : F.comp L = LinearMap.inl C Ω[C⁄B] Ω[C⁄A] := by
    apply productRelativeCotangentLinearMap_ext K A B C
    intro x
    change F (productCotangentSectionLeft K A B C (D B C (algebraMap A C x))) =
      (D B C (algebraMap A C x), 0)
    rw [productCotangentSectionLeft_D]
    exact productCotangentProjections_D_left K A B C x
  have hR : F.comp R = LinearMap.inr C Ω[C⁄B] Ω[C⁄A] := by
    letI : Algebra.IsPushout K A B C := Algebra.IsPushout.symm inferInstance
    apply productRelativeCotangentLinearMap_ext K B A C
    intro x
    change F (productCotangentSectionRight K A B C (D A C (algebraMap B C x))) =
      (0, D A C (algebraMap B C x))
    rw [productCotangentSectionRight_D]
    exact productCotangentProjections_D_right K A B C x
  refine { __ := F, invFun := G, left_inv := DFunLike.congr_fun hLeft, right_inv := ?_ }
  rintro ⟨x, y⟩
  have hx : F (L x) = (x, 0) := DFunLike.congr_fun hL x
  have hy : F (R y) = (0, y) := DFunLike.congr_fun hR y
  change F (L x + R y) = (x, y)
  rw [map_add, hx, hy] <;> simp

variable {ι κ : Type*}

/-- A basis of the absolute cotangent module of an affine product,
obtained by adjoining the two relative bases. -/
def productCotangentBasis (e : Module.Basis ι C Ω[C⁄B]) (f : Module.Basis κ C Ω[C⁄A]) :
    Module.Basis (ι ⊕ κ) C Ω[C⁄K] :=
  (e.prod f).map (productCotangentEquiv K A B C).symm

set_option backward.isDefEq.respectTransparency false in
theorem productCotangentBasis_inl (e : Module.Basis ι C Ω[C⁄B]) (f : Module.Basis κ C Ω[C⁄A])
    (i : ι) : productCotangentBasis K A B C e f (.inl i) = productCotangentSectionLeft K A B C (e i) := by
  change (productCotangentEquiv K A B C).symm (e.prod f (.inl i)) = _
  have h : e.prod f (.inl i) = (e i, 0) :=
    Prod.ext (Module.Basis.prod_apply_inl_fst e f i) (Module.Basis.prod_apply_inl_snd e f i)
  rw [h]
  change productCotangentSectionLeft K A B C (e i) + productCotangentSectionRight K A B C 0 = _
  rw [map_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
theorem productCotangentBasis_inr (e : Module.Basis ι C Ω[C⁄B]) (f : Module.Basis κ C Ω[C⁄A])
    (j : κ) : productCotangentBasis K A B C e f (.inr j) = productCotangentSectionRight K A B C (f j) := by
  change (productCotangentEquiv K A B C).symm (e.prod f (.inr j)) = _
  have h : e.prod f (.inr j) = (0, f j) :=
    Prod.ext (Module.Basis.prod_apply_inr_fst e f j) (Module.Basis.prod_apply_inr_snd e f j)
  rw [h]
  change productCotangentSectionLeft K A B C 0 + productCotangentSectionRight K A B C (f j) = _
  rw [map_zero, zero_add]

end

end Uniruledness.AbelianCover

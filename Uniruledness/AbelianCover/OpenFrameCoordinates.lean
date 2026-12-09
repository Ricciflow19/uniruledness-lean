import Uniruledness.AppendixA.FrameSectionCoordinates

/-!
# Frame coordinates of sections already defined on an affine open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

/-- The frame gives additive coordinates for all sections on its affine spectrum. -/
noncomputable def specSectionCoordinateAddEquiv {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (e : M ≅ structureModule (Spec A)) : Γ(M, ⊤) ≃+ A :=
  AddEquiv.ofBijective ((Scheme.ΓSpecIso A).hom.hom.toAddMonoidHom.comp (e.hom.app ⊤).hom)
    ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).hom).comp
      (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)))

theorem specSectionCoordinateAddEquiv_apply {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (e : M ≅ structureModule (Spec A)) (x : Γ(M, ⊤)) :
    specSectionCoordinateAddEquiv e x = specSectionCoordinate e x := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a section from a chart to a subchart, with the canonical
identification of the directly restricted module. -/
theorem restrictSection_factorization_onImage {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g] (k : X ⟶ Z) [IsOpenImmersion k] (h : f ≫ g = k)
    (N : Z.Modules) (hOpen : k ''ᵁ (⊤ : X.Opens) ≤ g ''ᵁ (⊤ : Y.Opens))
    (x : Γ(N, g ''ᵁ (⊤ : Y.Opens))) :
    (restrictionFactorization f g k h N).hom.app ⊤ (N.presheaf.map (homOfLE hOpen).op x) =
      restrictSection f (N.restrict g) x := by
  rw [restrictionFactorization_hom_app]
  change N.presheaf.map (eqToHom (show g ''ᵁ (f ''ᵁ (⊤ : X.Opens)) = k ''ᵁ ⊤ by simp [← h])).op
      (N.presheaf.map (homOfLE hOpen).op x) =
    N.presheaf.map (homOfLE (g.image_mono (le_top : f ''ᵁ (⊤ : X.Opens) ≤ ⊤))).op x
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
/-- In the frame induced from the larger chart, restriction of any local
section is the coefficient-ring map on its affine coordinate. -/
theorem specSectionCoordinate_restrict_onImage {Z : Scheme.{u}} {A B : CommRingCat.{u}}
    (p : A ⟶ B) [IsOpenImmersion (Spec.map p)] (g : Spec A ⟶ Z) [IsOpenImmersion g]
    (k : Spec B ⟶ Z) [IsOpenImmersion k] (h : Spec.map p ≫ g = k)
    {N : Z.Modules} (e : N.restrict g ≅ structureModule (Spec A))
    (hOpen : k ''ᵁ (⊤ : (Spec B).Opens) ≤ g ''ᵁ (⊤ : (Spec A).Opens))
    (x : Γ(N, g ''ᵁ (⊤ : (Spec A).Opens))) :
    specSectionCoordinate (restrictionFactorization (Spec.map p) g k h N ≪≫
      restrictFrame (Spec.map p) e) (N.presheaf.map (homOfLE hOpen).op x) =
      p (specSectionCoordinate e x) := by
  change specSectionCoordinate (restrictFrame (Spec.map p) e)
    ((restrictionFactorization (Spec.map p) g k h N).hom.app ⊤
      (N.presheaf.map (homOfLE hOpen).op x)) = _
  rw [restrictSection_factorization_onImage]
  exact specSectionCoordinate_restrict p e x

end Uniruledness.AbelianCover

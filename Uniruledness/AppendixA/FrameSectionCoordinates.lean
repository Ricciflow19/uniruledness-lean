import Uniruledness.AppendixA.ModuleSectionRestriction

/-!
# Coordinates of sections in a frame on a spectrum

Restriction of a section pulls back its coordinate in a restricted
frame. Changing the frame multiplies the coordinate by the change-of-frame unit.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

/-- Read a global section of a trivialized module as an element of the affine ring. -/
noncomputable def specSectionCoordinate {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (e : M ≅ structureModule (Spec A)) (x : Γ(M, ⊤)) : A :=
  (Scheme.ΓSpecIso A).hom (e.hom.app ⊤ x)

@[simp] theorem specSectionCoordinate_zero {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (e : M ≅ structureModule (Spec A)) : specSectionCoordinate e 0 = 0 := by
  change (Scheme.ΓSpecIso A).hom.hom ((e.hom.app ⊤).hom 0) = 0
  rw [(e.hom.app ⊤).hom.map_zero]
  exact (Scheme.ΓSpecIso A).hom.hom.map_zero

set_option backward.isDefEq.respectTransparency false in
theorem specSectionCoordinate_restrict {A B : CommRingCat.{u}} (g : A ⟶ B)
    [IsOpenImmersion (Spec.map g)] {M : (Spec A).Modules}
    (e : M ≅ structureModule (Spec A)) (x : Γ(M, ⊤)) :
    specSectionCoordinate (restrictFrame (Spec.map g) e) (restrictSection (Spec.map g) M x) =
      g (specSectionCoordinate e x) := by
  let f := Spec.map g
  change (Scheme.ΓSpecIso B).hom ((Scheme.Modules.restrictUnitIso f).hom.app ⊤
    (((Scheme.Modules.restrictFunctor f).map e.hom).app ⊤ (restrictSection f M x))) = _
  rw [restrictSection_naturality, restrictSection_structureModule]
  exact congrArg (fun k : Γ(Spec A, ⊤) ⟶ B => k (e.hom.app ⊤ x))
    (Scheme.ΓSpecIso_naturality g)

set_option backward.isDefEq.respectTransparency false in
theorem specSectionCoordinate_changeFrame {A : CommRingCat.{u}} {M : (Spec A).Modules}
    (e₁ e₂ : M ≅ structureModule (Spec A)) (x : Γ(M, ⊤)) :
    specSectionCoordinate e₂ x =
      (specStructureModuleIsoUnit (e₁.symm ≪≫ e₂) : A) * specSectionCoordinate e₁ x := by
  let p := (e₁.symm ≪≫ e₂).hom
  have hp : e₁.hom ≫ p = e₂.hom := by simp [p]
  have h₁ : structureModuleApp (Spec A) p ⊤ (e₁.hom.app ⊤ x) = e₂.hom.app ⊤ x := by
    exact congrArg (fun α : M ⟶ structureModule (Spec A) => α.app ⊤ x) hp
  have h₂ := structureModuleHom_apply (Spec A) p ⊤ (e₁.hom.app ⊤ x)
  change (Scheme.ΓSpecIso A).hom (e₂.hom.app ⊤ x) =
    (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A) p) *
      (Scheme.ΓSpecIso A).hom (e₁.hom.app ⊤ x)
  rw [← h₁, h₂, map_mul, mul_comm]
  rfl

end Uniruledness.AppendixA

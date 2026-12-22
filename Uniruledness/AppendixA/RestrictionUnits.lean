import Uniruledness.AppendixA.StructureSheafUnits

/-!
# Restriction of structure-module automorphisms

Under the description of an automorphism by a global unit, restriction
along an open immersion is pullback of that unit.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

/-- Restrict an automorphism and identify the restricted structure module with `𝒪_X`. -/
noncomputable def structureModuleIsoRestrict
    (e : structureModule Y ≅ structureModule Y) : structureModule X ≅ structureModule X :=
  (Scheme.Modules.restrictUnitIso f).symm ≪≫
    (Scheme.Modules.restrictFunctor f).mapIso e ≪≫ Scheme.Modules.restrictUnitIso f

theorem restrictTop_appIso_eq_appTop :
    Y.presheaf.map (homOfLE (le_top : f ''ᵁ (⊤ : X.Opens) ≤ ⊤)).op ≫
      (f.appIso ⊤).hom = f.appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  exact f.appLE_eq_app

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem structureModuleIsoUnit_restrict
    (e : structureModule Y ≅ structureModule Y) :
    structureModuleIsoUnit X (structureModuleIsoRestrict f e) =
      Units.map f.appTop.hom.toMonoidHom (structureModuleIsoUnit Y e) := by
  apply Units.ext
  change (f.appIso ⊤).hom (structureModuleApp Y e.hom (f ''ᵁ (⊤ : X.Opens))
    ((f.appIso ⊤).inv (1 : Γ(X, ⊤)))) = f.appTop (structureModuleHomScalar Y e.hom)
  rw [map_one, structureModuleHom_one]
  exact congrArg (fun h : Γ(Y, ⊤) ⟶ Γ(X, ⊤) => h (structureModuleHomScalar Y e.hom))
    (restrictTop_appIso_eq_appTop f)

theorem structureModuleIsoUnit_changeFrame {M : X.Modules}
    (e₁ e₂ e₃ : M ≅ structureModule X) :
    structureModuleIsoUnit X (e₁.symm ≪≫ e₂) * structureModuleIsoUnit X (e₂.symm ≪≫ e₃) =
      structureModuleIsoUnit X (e₁.symm ≪≫ e₃) := by
  apply Units.ext
  change structureModuleHomScalar X (e₁.inv ≫ e₂.hom) *
    structureModuleHomScalar X (e₂.inv ≫ e₃.hom) =
      structureModuleHomScalar X (e₁.inv ≫ e₃.hom)
  rw [← structureModuleHomScalar_comp]
  simp

/-- Read the scalar of a structure-module automorphism on a spectrum in its coordinate ring. -/
noncomputable def specStructureModuleIsoUnit {R : CommRingCat.{u}}
    (e : structureModule (Spec R) ≅ structureModule (Spec R)) : Rˣ :=
  Units.map (Scheme.ΓSpecIso R).hom.hom.toMonoidHom (structureModuleIsoUnit (Spec R) e)

theorem specStructureModuleIsoUnit_restrict {R S : CommRingCat.{u}} (g : R ⟶ S)
    [IsOpenImmersion (Spec.map g)] (e : structureModule (Spec R) ≅ structureModule (Spec R)) :
    specStructureModuleIsoUnit (structureModuleIsoRestrict (Spec.map g) e) =
      Units.map g.hom.toMonoidHom (specStructureModuleIsoUnit e) := by
  rw [specStructureModuleIsoUnit, structureModuleIsoUnit_restrict, specStructureModuleIsoUnit]
  apply Units.ext
  exact congrArg (fun h : Γ(Spec R, ⊤) ⟶ S => h (structureModuleHomScalar (Spec R) e.hom))
    (Scheme.ΓSpecIso_naturality g)

/-- Multiplication by a unit of the affine ring, viewed as a module automorphism. -/
noncomputable def specStructureModuleIsoOfUnit {A : CommRingCat.{u}} (a : Aˣ) :
    structureModule (Spec A) ≅ structureModule (Spec A) :=
  structureModuleIsoOfUnit (Spec A) (Units.map (Scheme.ΓSpecIso A).inv.hom.toMonoidHom a)

@[simp] theorem specStructureModuleIsoUnit_ofUnit {A : CommRingCat.{u}} (a : Aˣ) :
    specStructureModuleIsoUnit (specStructureModuleIsoOfUnit a) = a := by
  apply Units.ext
  change (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A)
    (structureModuleMultiply (Spec A) ((Scheme.ΓSpecIso A).inv (a : A)))) = (a : A)
  rw [structureModuleHomScalar_multiply]
  exact (Scheme.ΓSpecIso A).inv_hom_id_apply (a : A)

theorem specStructureModuleIsoUnit_trans {A : CommRingCat.{u}}
    (e d : structureModule (Spec A) ≅ structureModule (Spec A)) :
    specStructureModuleIsoUnit (e ≪≫ d) = specStructureModuleIsoUnit e * specStructureModuleIsoUnit d := by
  apply Units.ext
  change (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A) (e.hom ≫ d.hom)) =
    (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A) e.hom) *
      (Scheme.ΓSpecIso A).hom (structureModuleHomScalar (Spec A) d.hom)
  rw [structureModuleHomScalar_comp, map_mul]

@[simp] theorem specStructureModuleIsoUnit_symm {A : CommRingCat.{u}}
    (e : structureModule (Spec A) ≅ structureModule (Spec A)) :
    specStructureModuleIsoUnit e.symm = (specStructureModuleIsoUnit e)⁻¹ := by
  apply Units.ext
  rfl

end Uniruledness.AppendixA

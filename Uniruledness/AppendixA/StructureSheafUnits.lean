import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Automorphisms of the structure sheaf

An automorphism of the structure sheaf as a module is multiplication by
a unique global unit. The description uses the component at the top open
and its restrictions to all opens.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable (X : Scheme.{u})

noncomputable abbrev structureModule : X.Modules := SheafOfModules.unit X.ringCatSheaf

noncomputable def structureModuleApp (f : structureModule X ⟶ structureModule X)
    (U : X.Opens) : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U) := (f.val.app (op U)).hom

noncomputable def structureModuleHomScalar (f : structureModule X ⟶ structureModule X) : Γ(X, ⊤) :=
  structureModuleApp X f ⊤ 1

theorem structureModuleHom_apply (f : structureModule X ⟶ structureModule X)
    (U : X.Opens) (r : Γ(X, U)) :
    structureModuleApp X f U r = r * structureModuleApp X f U 1 := by
  have h := (structureModuleApp X f U).map_smul r (1 : Γ(X, U))
  simpa [smul_eq_mul] using h

theorem structureModuleHom_one (f : structureModule X ⟶ structureModule X) (U : X.Opens) :
    structureModuleApp X f U 1 =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (structureModuleHomScalar X f) := by
  let g : op (⊤ : X.Opens) ⟶ op U := (homOfLE le_top).op
  have h := PresheafOfModules.naturality_apply f.val g (1 : Γ(X, ⊤))
  change structureModuleApp X f U (X.presheaf.map g (1 : Γ(X, ⊤))) =
    X.presheaf.map g (structureModuleHomScalar X f) at h
  rwa [map_one] at h

theorem structureModuleHomScalar_injective :
    Function.Injective (structureModuleHomScalar X) := by
  intro f g h
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  obtain ⟨U⟩ := V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change structureModuleApp X f U r = structureModuleApp X g U r
  rw [structureModuleHom_apply X f U r, structureModuleHom_apply X g U r,
    structureModuleHom_one X f U, structureModuleHom_one X g U, h]

noncomputable def structureModuleSection (a : Γ(X, ⊤)) : (structureModule X).sections :=
  (structureModule X).val.sectionsMk
    (fun U => X.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op a) (by
      intro U V f
      change X.presheaf.map f (X.presheaf.map (homOfLE (le_top : unop U ≤ ⊤)).op a) =
        X.presheaf.map (homOfLE (le_top : unop V ≤ ⊤)).op a
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      congr 2)

noncomputable def structureModuleMultiply (a : Γ(X, ⊤)) : structureModule X ⟶ structureModule X :=
  (structureModule X).unitHomEquiv.symm (structureModuleSection X a)

@[simp] theorem structureModuleHomScalar_multiply (a : Γ(X, ⊤)) :
    structureModuleHomScalar X (structureModuleMultiply X a) = a := by
  change ((structureModule X).unitHomEquiv (structureModuleMultiply X a)).val (op ⊤) = a
  rw [structureModuleMultiply, Equiv.apply_symm_apply]
  change X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op a = a
  have he : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
    Subsingleton.elim _ _
  exact congrArg (fun e : Γ(X, ⊤) ⟶ Γ(X, ⊤) => e a)
    ((congrArg X.presheaf.map he).trans (X.presheaf.map_id (op ⊤)))

@[simp] theorem structureModuleHomScalar_id :
    structureModuleHomScalar X (𝟙 (structureModule X)) = 1 := rfl

theorem structureModuleHomScalar_comp (f g : structureModule X ⟶ structureModule X) :
    structureModuleHomScalar X (f ≫ g) =
      structureModuleHomScalar X f * structureModuleHomScalar X g := by
  change structureModuleApp X g ⊤ (structureModuleHomScalar X f) = _
  exact structureModuleHom_apply X g ⊤ _

/-- The global unit of an automorphism of the structure module. -/
noncomputable def structureModuleIsoUnit (e : structureModule X ≅ structureModule X) : Γ(X, ⊤)ˣ where
  val := structureModuleHomScalar X e.hom
  inv := structureModuleHomScalar X e.inv
  val_inv := by rw [← structureModuleHomScalar_comp, e.hom_inv_id, structureModuleHomScalar_id]
  inv_val := by rw [← structureModuleHomScalar_comp, e.inv_hom_id, structureModuleHomScalar_id]

noncomputable def structureModuleIsoOfUnit (a : Γ(X, ⊤)ˣ) : structureModule X ≅ structureModule X where
  hom := structureModuleMultiply X a
  inv := structureModuleMultiply X (↑a⁻¹ : Γ(X, ⊤))
  hom_inv_id := structureModuleHomScalar_injective X (by
    rw [structureModuleHomScalar_comp, structureModuleHomScalar_multiply,
      structureModuleHomScalar_multiply, structureModuleHomScalar_id]
    exact a.val_inv)
  inv_hom_id := structureModuleHomScalar_injective X (by
    rw [structureModuleHomScalar_comp, structureModuleHomScalar_multiply,
      structureModuleHomScalar_multiply, structureModuleHomScalar_id]
    exact a.inv_val)

/-- The units of the global section ring classify structure-module automorphisms. -/
noncomputable def structureModuleUnitsEquiv : Γ(X, ⊤)ˣ ≃ (structureModule X ≅ structureModule X) where
  toFun := structureModuleIsoOfUnit X
  invFun := structureModuleIsoUnit X
  left_inv a := Units.ext (structureModuleHomScalar_multiply X a)
  right_inv e := by
    apply Iso.ext
    apply structureModuleHomScalar_injective X
    exact structureModuleHomScalar_multiply X (structureModuleHomScalar X e.hom)

end Uniruledness.AppendixA

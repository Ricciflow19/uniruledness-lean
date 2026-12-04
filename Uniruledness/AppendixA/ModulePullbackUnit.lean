import Uniruledness.AppendixA.ModuleGlobalFrames
import Uniruledness.AppendixA.ModulePushforwardUnits

/-!
# Pullback of the structure module

The morphism adjoint to the structure-module map into a direct image
is an isomorphism. This follows by identifying maps from a structure
module with global sections.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u

section

variable {X : Scheme.{u}} (M : X.Modules)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at the global section `1` identifies module maps from the structure module with global sections. -/
noncomputable def globalSectionHomEquiv : Γ(M, ⊤) ≃ (structureModule X ⟶ M) where
  toFun := globalSectionHom M
  invFun φ := φ.app ⊤ (1 : Γ(X, ⊤))
  left_inv x := by
    change (globalSectionHom M x).app ⊤ (1 : Γ(X, ⊤)) = x
    rw [globalSectionHom_app_one]
    have he : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    exact congrArg (fun a : Γ(M, ⊤) ⟶ Γ(M, ⊤) => a x)
      ((congrArg M.presheaf.map he).trans (M.presheaf.map_id (op ⊤)))
  right_inv φ := by
    apply M.unitHomEquiv.injective
    rw [globalSectionHom, Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro V
    let U := unop V
    let j : op (⊤ : X.Opens) ⟶ V := (homOfLE (le_top : U ≤ ⊤)).op
    change M.presheaf.map j (φ.app ⊤ (1 : Γ(X, ⊤))) = φ.app U (1 : Γ(X, U))
    exact PresheafOfModules.sections_property (M.unitHomEquiv φ) j

end

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the structure module is the structure module of the source scheme. -/
noncomputable def pullbackStructureModuleIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (structureModule Y) ≅ structureModule X := by
  let F := Scheme.Modules.pullback f
  let P := Scheme.Modules.pushforward f
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let T := F.obj (structureModule Y)
  let e : T ⟶ structureModule X := (adj.homEquiv _ _).symm (pushforwardUnitMap f)
  have hb (N : X.Modules) : Function.Bijective (fun φ : structureModule X ⟶ N => e ≫ φ) := by
    let A := globalSectionHomEquiv N
    let B := globalSectionHomEquiv (P.obj N)
    let H : (structureModule X ⟶ N) ≃ (structureModule Y ⟶ P.obj N) :=
      A.symm.trans B
    let E := H.trans (adj.homEquiv (structureModule Y) N).symm
    have hpush (φ : structureModule X ⟶ N) : pushforwardUnitMap f ≫ P.map φ = H φ := by
      apply B.symm.injective
      change (pushforwardUnitMap f ≫ P.map φ).app ⊤ (1 : Γ(Y, ⊤)) = B.symm (B (A.symm φ))
      rw [Equiv.symm_apply_apply, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        pushforwardUnitMap_app_one, Scheme.Modules.pushforward_map_app]
      rfl
    have he : (fun φ : structureModule X ⟶ N => e ≫ φ) = E := by
      funext φ
      apply (adj.homEquiv (structureModule Y) N).injective
      rw [adj.homEquiv_naturality_right]
      change (adj.homEquiv (structureModule Y) (structureModule X))
          ((adj.homEquiv (structureModule Y) (structureModule X)).symm (pushforwardUnitMap f)) ≫ P.map φ =
        (adj.homEquiv (structureModule Y) N) ((adj.homEquiv (structureModule Y) N).symm (H φ))
      simp only [Equiv.apply_symm_apply, hpush]
    rw [he]
    exact E.bijective
  let r := ((hb T).surjective (𝟙 T)).choose
  have hr : e ≫ r = 𝟙 T := ((hb T).surjective (𝟙 T)).choose_spec
  have hs : r ≫ e = 𝟙 _ := by
    apply (hb (structureModule X)).injective
    change e ≫ (r ≫ e) = e ≫ 𝟙 _
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  exact ⟨e, r, hr, hs⟩

end Uniruledness.AppendixA

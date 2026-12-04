import Uniruledness.AppendixA.ModulePushforwardUnits

/-!
# Direct images through a factorization

A factorization of a scheme morphism induces a comparison between the
direct images of the structure modules. On sections it is the ring map
of the factorization. It is an isomorphism over opens where the first
map is an open immersion containing the relevant inverse image.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)

/-- The direct-image map on structure modules induced by a factorization. -/
noncomputable def pushforwardUnitFactor :
    (Scheme.Modules.pushforward g).obj (structureModule Y) ⟶
      (Scheme.Modules.pushforward k).obj (structureModule X) :=
  (Scheme.Modules.pushforward g).map (pushforwardUnitMap f) ≫
    (Scheme.Modules.pushforwardComp f g).hom.app (structureModule X) ≫
      (Scheme.Modules.pushforwardCongr h).hom.app (structureModule X)

include h in
private theorem factorPreimage_eq (U : Z.Opens) : k ⁻¹ᵁ U = f ⁻¹ᵁ (g ⁻¹ᵁ U) :=
  (congrArg (fun a => a ⁻¹ᵁ U) h).symm

set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitFactor_app (U : Z.Opens) (a : Γ(Y, g ⁻¹ᵁ U)) :
    (pushforwardUnitFactor f g k h).app U a =
      f.appLE (g ⁻¹ᵁ U) (k ⁻¹ᵁ U) (factorPreimage_eq f g k h U).le a := by
  simp only [pushforwardUnitFactor, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    Category.id_comp]
  change X.presheaf.map (eqToHom (factorPreimage_eq f g k h U)).op
      ((pushforwardUnitMap f).app (g ⁻¹ᵁ U) a) = _
  rw [pushforwardUnitMap_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitFactor_app_isIso [IsOpenImmersion f] (U : Z.Opens) (hU : g ⁻¹ᵁ U ≤ f.opensRange) :
    IsIso ((pushforwardUnitFactor f g k h).app U) := by
  let a : Γ(Y, g ⁻¹ᵁ U) ⟶ Γ(X, k ⁻¹ᵁ U) :=
    f.appLE (g ⁻¹ᵁ U) (k ⁻¹ᵁ U) (factorPreimage_eq f g k h U).le
  let e := factorPreimage_eq f g k h U
  let _ : IsIso (f.app (g ⁻¹ᵁ U)) := f.isIso_app _ hU
  let _ : IsIso a := by
    change IsIso (f.app (g ⁻¹ᵁ U) ≫ X.presheaf.map (eqToHom e).op)
    infer_instance
  let F := forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{u}
  have ha : (pushforwardUnitFactor f g k h).app U = F.map a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact pushforwardUnitFactor_app f g k h U x
  rw [ha]
  exact F.map_isIso a

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitFactor_comp {W : Scheme.{u}} (e : W ⟶ X) (l : W ⟶ Z) (hl : e ≫ k = l) :
    pushforwardUnitFactor f g k h ≫ pushforwardUnitFactor e k l hl =
      pushforwardUnitFactor (e ≫ f) g l ((Category.assoc e f g).trans ((congrArg (e ≫ ·) h).trans hl)) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let U := unop V
  change (pushforwardUnitFactor e k l hl).app U ((pushforwardUnitFactor f g k h).app U x) =
    (pushforwardUnitFactor (e ≫ f) g l _).app U x
  simp only [pushforwardUnitFactor_app]
  exact congrArg (fun p : Γ(Y, g ⁻¹ᵁ U) ⟶ Γ(W, l ⁻¹ᵁ U) => p x)
    (Scheme.Hom.appLE_comp_appLE e f _ _ _ _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem structureModuleMultiply_app {X : Scheme.{u}} (a : Γ(X, ⊤)) (U : X.Opens) (x : Γ(X, U)) :
    (structureModuleMultiply X a).app U x = x * X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a := by
  change structureModuleApp X (structureModuleMultiply X a) U x = _
  rw [structureModuleHom_apply, structureModuleHom_one, structureModuleHomScalar_multiply]

set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitFactor_multiply (a : Γ(Y, ⊤)) :
    (Scheme.Modules.pushforward g).map (structureModuleMultiply Y a) ≫ pushforwardUnitFactor f g k h =
      pushforwardUnitFactor f g k h ≫ (Scheme.Modules.pushforward k).map (structureModuleMultiply X (f.appTop a)) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let U := unop V
  let W := g ⁻¹ᵁ U
  let W' := k ⁻¹ᵁ U
  let r := f.appLE W W' (factorPreimage_eq f g k h U).le
  have hr : Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ≫ r =
      f.appTop ≫ X.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op := by
    dsimp only [r]
    rw [Scheme.Hom.map_appLE]
    rfl
  change (pushforwardUnitFactor f g k h).app U ((structureModuleMultiply Y a).app W x) =
    (structureModuleMultiply X (f.appTop a)).app W' ((pushforwardUnitFactor f g k h).app U x)
  simp only [pushforwardUnitFactor_app, structureModuleMultiply_app, map_mul]
  exact congrArg (r x * ·) (congrArg (fun p : Γ(Y, ⊤) ⟶ Γ(X, W') => p a) hr)

end Uniruledness.AppendixA

import Uniruledness.AppendixA.StructureSheafUnits

/-!
# The structure module and direct image

The ring maps of a scheme morphism give a morphism from the structure
module to the direct image of the source structure module.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

/-- The canonical morphism from the target structure module to the direct image. -/
noncomputable def pushforwardUnitMap :
    structureModule Y ⟶ (Scheme.Modules.pushforward f).obj (structureModule X) :=
  let P := (Scheme.Modules.pushforward f).obj (structureModule X)
  P.unitHomEquiv.symm <| P.val.sectionsMk
    (fun U => (1 : Γ(X, f ⁻¹ᵁ unop U))) (by
      intro U V i
      change X.presheaf.map ((TopologicalSpace.Opens.map f.base).op.map i)
        (1 : Γ(X, f ⁻¹ᵁ unop U)) = (1 : Γ(X, f ⁻¹ᵁ unop V))
      exact map_one _)

set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitMap_app_one (U : Y.Opens) :
    (pushforwardUnitMap f).app U (1 : Γ(Y, U)) = (1 : Γ(X, f ⁻¹ᵁ U)) := by
  let P := (Scheme.Modules.pushforward f).obj (structureModule X)
  change (P.unitHomEquiv (pushforwardUnitMap f)).val (op U) = _
  rw [pushforwardUnitMap, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitMap_app (U : Y.Opens) (a : Γ(Y, U)) :
    (pushforwardUnitMap f).app U a = f.app U a := by
  let b : Γ(X, f ⁻¹ᵁ U) := (pushforwardUnitMap f).app U (1 : Γ(Y, U))
  have hb : b = 1 := pushforwardUnitMap_app_one f U
  have h := ((pushforwardUnitMap f).val.app (op U)).hom.map_smul a (1 : Γ(Y, U))
  change (pushforwardUnitMap f).app U (a * 1) = f.app U a * b at h
  rw [hb, mul_one, mul_one] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
theorem pushforwardUnitMap_comp (g : Y ⟶ Z) :
    pushforwardUnitMap g ≫ (Scheme.Modules.pushforward g).map (pushforwardUnitMap f) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (structureModule X) = pushforwardUnitMap (f ≫ g) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  let U := unop V
  change (pushforwardUnitMap f).app (g ⁻¹ᵁ U) ((pushforwardUnitMap g).app U a) =
    (pushforwardUnitMap (f ≫ g)).app U a
  rw [pushforwardUnitMap_app, pushforwardUnitMap_app, pushforwardUnitMap_app, Scheme.Hom.comp_app]
  rfl

end Uniruledness.AppendixA

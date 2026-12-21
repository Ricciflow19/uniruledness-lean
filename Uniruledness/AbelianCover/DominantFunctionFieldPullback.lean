import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The function field map of a dominant morphism
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f]

/-- A dominant morphism of integral schemes takes the generic point to
the generic point. -/
theorem dominant_genericPoint_eq : f (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image f.continuous
  rw [Set.image_univ, f.denseRange.closure_range] at h
  exact h.eq (genericPoint_spec Y)

/-- Pullback of rational functions along a dominant morphism, using the
actual map of stalks at the generic points. -/
def dominantFunctionFieldMap : Y.functionField ⟶ X.functionField :=
  eqToHom (congrArg (fun y : Y => Y.presheaf.stalk y) (dominant_genericPoint_eq f).symm) ≫
    f.stalkMap (genericPoint X)

theorem dominant_preimage_nonempty (U : Y.Opens) [Nonempty U] :
    Nonempty (f ⁻¹ᵁ U) := by
  have hη : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hx : genericPoint X ∈ f ⁻¹ᵁ U := by
    change f (genericPoint X) ∈ U
    rw [dominant_genericPoint_eq f]
    exact hη
  exact ⟨⟨genericPoint X, hx⟩⟩

private theorem germ_comp_eqToHom (U : Y.Opens) {x y : Y} (e : x = y)
    (hx : x ∈ U) (hy : y ∈ U) :
    Y.presheaf.germ U x hx ≫ eqToHom (congrArg (fun z : Y => Y.presheaf.stalk z) e) =
      Y.presheaf.germ U y hy := by
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a rational function represented by a section agrees
with first pulling back the section and then taking its generic germ. -/
theorem dominantFunctionFieldMap_germ (U : Y.Opens) [Nonempty U] :
    letI := dominant_preimage_nonempty f U
    Y.germToFunctionField U ≫ dominantFunctionFieldMap f =
      f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  letI := dominant_preimage_nonempty f U
  have hη : f (genericPoint X) ∈ U := by
    rw [dominant_genericPoint_eq f]
    exact ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  unfold dominantFunctionFieldMap
  change (Y.presheaf.germ U (genericPoint Y) _) ≫
      (eqToHom (congrArg (fun y : Y => Y.presheaf.stalk y) (dominant_genericPoint_eq f).symm) ≫
        f.stalkMap (genericPoint X)) =
    f.app U ≫ X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hη
  rw [← Category.assoc, germ_comp_eqToHom U (dominant_genericPoint_eq f).symm _ hη, f.germ_stalkMap U (genericPoint X) hη]

/-- The section pullback of a dominant morphism of integral schemes
is injective on every nonempty open. -/
theorem dominant_app_injective (U : Y.Opens) [Nonempty U] :
    Function.Injective (f.app U) := by
  letI := dominant_preimage_nonempty f U
  intro a b hab
  apply Y.germToFunctionField_injective U
  apply (dominantFunctionFieldMap f).hom.injective
  have h := dominantFunctionFieldMap_germ f U
  change (Y.germToFunctionField U ≫ dominantFunctionFieldMap f) a =
    (Y.germToFunctionField U ≫ dominantFunctionFieldMap f) b
  rw [h]
  exact congrArg (X.germToFunctionField (f ⁻¹ᵁ U)) hab


private theorem fromSpecStalk_eqToHom {x y : Y} (h : x = y) :
    Spec.map (eqToHom (congrArg (fun z : Y => Y.presheaf.stalk z) h)) ≫ Y.fromSpecStalk x =
      Y.fromSpecStalk y := by
  subst y
  simp

/-- The actual generic-point morphism of the source factors through
the generic-point morphism of the target by the function-field map. -/
theorem dominantFunctionFieldMap_fromSpec :
    Spec.map (dominantFunctionFieldMap f) ≫ Y.fromSpecStalk (genericPoint Y) =
      X.fromSpecStalk (genericPoint X) ≫ f := by
  unfold dominantFunctionFieldMap
  rw [Spec.map_comp, Category.assoc, fromSpecStalk_eqToHom (dominant_genericPoint_eq f).symm,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

end

end Uniruledness.AbelianCover

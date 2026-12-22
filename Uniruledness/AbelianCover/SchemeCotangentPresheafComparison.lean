import Uniruledness.AbelianCover.SchemeRelativeCotangentSheaf

/-!
# Comparing the structured cotangent presheaf with the section-ring cochains
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
/-- The module-valued presheaf and the structured presheaf use the same
underlying differential module on every open. -/
theorem schemeRelativeCotangentPresheaf_obj_eq (U : X.Opensᵒᵖ) :
    ((schemeRelativeCotangentPresheaf K f).obj U : Type u) =
      ((schemeCotangentPresheaf K f).obj U : Type u) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The relative universal derivation commutes with the same actual
section restriction used in the Čech cochains. -/
theorem schemeRelativeCotangentPresheaf_map_D {U V : X.Opensᵒᵖ} (j : U ⟶ V) (x : X.presheaf.obj U) :
    ((schemeRelativeCotangentPresheaf K f).map j).hom ((schemeRelativeCotangentDerivation K f).d x) =
      (schemeRelativeCotangentDerivation K f).d (X.presheaf.map j x) :=
  ((schemeRelativeCotangentDerivation K f).d_map j x).symm

end

end Uniruledness.AbelianCover

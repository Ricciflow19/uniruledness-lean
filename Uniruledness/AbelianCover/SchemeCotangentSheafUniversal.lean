import Uniruledness.AbelianCover.SchemeRelativeCotangentSheaf

/-!
# The universal property of the relative cotangent sheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

/-- A sheaf-valued relative derivation, viewed on the underlying module
presheaf with the same structure-ring action. -/
abbrev SchemeCotangentSheafDerivation (M : X.Modules) :=
  PresheafOfModulesOfCommRing.Derivation'
    ((PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj
      ((SheafOfModules.forget X.ringCatSheaf).obj M)) (schemeSectionsGroundNatTrans K f)

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sheafification of the relative differential presheaf represents
relative derivations with values in any scheme module. -/
def schemeCotangentSheafHomEquivDerivation (M : X.Modules) :
    (schemeRelativeCotangentSheaf K f ⟶ M) ≃ SchemeCotangentSheafDerivation K f M := by
  let U := DifferentialsConstruction.isUniversal' (schemeSectionsGroundNatTrans K f)
  let E := PresheafOfModules.sheafificationHomEquiv (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj) (P := schemeRelativeCotangentPresheaf K f) (F := M)
  exact
    { toFun := fun g => (schemeRelativeCotangentDerivation K f).postcomp (E g)
      invFun := fun d => E.symm (U.desc d)
      left_inv := fun g => by
        apply E.injective
        rw [Equiv.apply_symm_apply]
        exact U.postcomp_injective _ _ (U.fac _)
      right_inv := fun d => by
        change (schemeRelativeCotangentDerivation K f).postcomp (E (E.symm (U.desc d))) = d
        rw [Equiv.apply_symm_apply]
        exact U.fac d }

/-- The universal derivation of the cotangent sheaf itself is the
derivation corresponding to its identity morphism. -/
def schemeCotangentSheafUniversalDerivation :
    SchemeCotangentSheafDerivation K f (schemeRelativeCotangentSheaf K f) :=
  schemeCotangentSheafHomEquivDerivation K f _ (𝟙 _)

end

end Uniruledness.AbelianCover

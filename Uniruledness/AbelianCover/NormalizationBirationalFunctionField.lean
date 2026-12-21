import Uniruledness.AbelianCover.FiniteBirationalWallMapIso
import Uniruledness.AbelianCover.NormalizationSectionRestriction

/-!
# The function-field pullback of the birational normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Y) [IsDominant f] (g : Y ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
/-- Pullback of rational functions by a dominant morphism respects
the ground field maps. -/
theorem dominantFunctionFieldMap_ground :
    (dominantFunctionFieldMap f).hom.comp (genericPointGroundMap K g) =
      genericPointGroundMap K (f ≫ g) := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map (Spec.preimage (Y.fromSpecStalk (genericPoint Y) ≫ g) ≫ dominantFunctionFieldMap f) =
    Spec.map (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ (f ≫ g)))
  rw [Spec.map_comp,Spec.map_preimage,← Category.assoc,dominantFunctionFieldMap_fromSpec,
    Category.assoc,Spec.map_preimage]

variable (X)

local instance birationalNormalizationSurjective : Surjective (fieldNormalizationMap X X.functionField) :=
  ⟨fieldNormalizationMap_surjective X X.functionField⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identification of the normalization's function field with
the original function field is inverse to the actual dominant pullback. -/
theorem normalizationFunctionFieldEquiv_comp_dominantMap_self
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    (fieldNormalizationFunctionFieldEquiv X X.functionField U hU).toRingHom.comp
      (dominantFunctionFieldMap (fieldNormalizationMap X X.functionField)).hom =
        RingHom.id X.functionField := by
  let F := X.functionField
  let N := fieldNormalization X F
  let n := fieldNormalizationMap X F
  let A := Γ(X,U)
  letI : Algebra A F := (X.germToFunctionField U).hom.toAlgebra
  letI : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  letI : Nonempty (n ⁻¹ᵁ U) := fieldNormalization_preimage_nonempty X F U
  let E := fieldNormalizationFunctionFieldEquiv X F U hU
  apply IsFractionRing.ringHom_ext (A := A)
  intro a
  have h := ConcreteCategory.congr_hom (dominantFunctionFieldMap_germ n U) a
  change E (dominantFunctionFieldMap n (X.germToFunctionField U a)) = X.germToFunctionField U a
  change dominantFunctionFieldMap n (X.germToFunctionField U a) =
    N.germToFunctionField (n ⁻¹ᵁ U) (n.app U a) at h
  rw [h,fieldNormalizationFunctionFieldEquiv_germ X F U hU]
  exact ConcreteCategory.congr_hom (normalizationSectionsToField_comp_app X F U hU) a

/-- Normalization in the original field is birational at the level
of actual scheme function fields. -/
theorem normalizationFunctionFieldMap_bijective
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Function.Bijective (dominantFunctionFieldMap (fieldNormalizationMap X X.functionField)) := by
  let F := X.functionField
  let n := fieldNormalizationMap X F
  let E := fieldNormalizationFunctionFieldEquiv X F U hU
  refine ⟨(dominantFunctionFieldMap n).hom.injective,fun z => ⟨E z,?_⟩⟩
  apply E.injective
  exact DFunLike.congr_fun (normalizationFunctionFieldEquiv_comp_dominantMap_self X U hU) (E z)

end

end Uniruledness.AbelianCover

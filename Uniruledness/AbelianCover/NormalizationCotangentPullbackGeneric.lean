import Uniruledness.AbelianCover.NormalizationCotangentRationalMap
import Uniruledness.AbelianCover.SchemeCotangentPresheafPullback

/-!
# Base cotangent pullback in the common normalization field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K]
variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]
variable (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback to the normalization followed by generic evaluation is
the base germ followed by inclusion of the base function field. -/
theorem normalizationSectionPullback_toField (U : X.Opens) [Nonempty U] :
    (fieldNormalizationMap X L).appLE U ((fieldNormalizationMap X L) ⁻¹ᵁ U) le_rfl ≫
      normalizationSectionsToField X L U =
        X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) := by
  let c := extensionGenericMap X L
  have hc : c (IsLocalRing.closedPoint L) ∈ U := by
    rw [extensionGenericMap_apply]
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have hTop := Scheme.preimage_eq_top_of_closedPoint_mem c hc
  have hMap : homOfLE hTop.ge = eqToHom hTop.symm := Subsingleton.elim _ _
  simp only [normalizationSectionsToField, Scheme.Hom.appLE_comp_appLE_assoc, extensionToNormalization_comp]
  change c.appLE U ⊤ hTop.ge ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom = _
  unfold Scheme.Hom.appLE
  rw [hMap, Category.assoc]
  exact (Scheme.germ_stalkClosedPointTo c U hc).symm.trans
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (algebraMap X.functionField L)) U hc)

set_option maxHeartbeats 2700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base germ into the normalization field is a map of ground algebras. -/
def baseSectionToNormalizationField (U : X.Opens) [Nonempty U] :
    letI := normalizationFieldGroundAlgebra K X L f
    (schemeSectionsOver K f).obj (op U) →ₐ[K] L := by
  letI := normalizationFieldGroundAlgebra K X L f
  let p := fieldNormalizationMap X L
  let g := ((schemeSectionsOverPullback K f p).app (op U)).hom
  let h := normalizationSectionFieldAlgHom K X L f U
  refine
    { toRingHom := (X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L)).hom
      commutes' := fun a => ?_ }
  have e := ConcreteCategory.congr_hom (normalizationSectionPullback_toField X L U)
    (algebraMap K ((schemeSectionsOver K f).obj (op U)) a)
  exact e.symm.trans ((h.comp g).commutes a)

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual pullback of base differentials agrees with the cotangent
map of the base germ in the common function field. -/
theorem normalizationCotangentPullback_toField (U : X.Opens) [Nonempty U]
    (x : (schemeCotangentPresheaf K f).obj (op U)) :
    letI := normalizationFieldGroundAlgebra K X L f
    normalizationCotangentRationalMap K X L f U
      ((schemeCotangentPresheafPullback K f (fieldNormalizationMap X L)).app (op U) x) =
      cotangentOfAlgHom (baseSectionToNormalizationField K X L f U) x := by
  letI := normalizationFieldGroundAlgebra K X L f
  let g := ((schemeSectionsOverPullback K f (fieldNormalizationMap X L)).app (op U)).hom
  let h := normalizationSectionFieldAlgHom K X L f U
  have e : h.comp g = baseSectionToNormalizationField K X L f U := by
    apply AlgHom.ext
    intro a
    exact ConcreteCategory.congr_hom (normalizationSectionPullback_toField X L U) a
  change cotangentOfAlgHom h (cotangentOfAlgHom g x) = _
  exact DFunLike.congr_fun ((cotangentOfAlgHom_comp g h).symm.trans
    (congrArg cotangentOfAlgHom e)) x

end

end Uniruledness.AbelianCover

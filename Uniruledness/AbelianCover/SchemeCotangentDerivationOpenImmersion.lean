import Uniruledness.AbelianCover.SchemeCotangentSheafUniversal
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Relative derivations and open immersion restriction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X)

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeGroundHom_comp_app (U : X.Opens) :
    schemeSectionsGroundHom K f U ≫ j.app U =
      schemeSectionsGroundHom K (j ≫ f) (j ⁻¹ᵁ U) := by
  rw [Scheme.Hom.app_eq_appLE j]
  simp only [schemeSectionsGroundHom, Category.assoc, Scheme.Hom.appLE_comp_appLE]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative derivatives on the source give relative derivatives
into the pushforward module, by pulling back each function first. -/
def schemeCotangentDerivationPushforward (M : Y.Modules)
    (d : SchemeCotangentSheafDerivation K (j ≫ f) M) :
    SchemeCotangentSheafDerivation K f ((Scheme.Modules.pushforward j).obj M) where
  d {U} := (d.d (X := op (j ⁻¹ᵁ U.unop))).comp (j.app U.unop).hom.toAddMonoidHom
  d_mul {U} x y := by
    change d.d (j.app U.unop (x * y)) = j.app U.unop x • d.d (j.app U.unop y) +
      j.app U.unop y • d.d (j.app U.unop x)
    rw [map_mul, d.d_mul]
  d_map {U V} i x := by
    let i' := ((TopologicalSpace.Opens.map j.base).map i.unop).op
    have h := ConcreteCategory.congr_hom (j.naturality i) x
    change j.app V.unop (X.presheaf.map i x) = Y.presheaf.map i' (j.app U.unop x) at h
    change d.d (j.app V.unop (X.presheaf.map i x)) = M.presheaf.map i' (d.d (j.app U.unop x))
    rw [h]
    exact d.d_map i' (j.app U.unop x)
  d_app {U} k := by
    have h := ConcreteCategory.congr_hom (schemeGroundHom_comp_app K f j U.unop) k
    change d.d (j.app U.unop (schemeSectionsGroundHom K f U.unop k)) = 0
    rw [show j.app U.unop (schemeSectionsGroundHom K f U.unop k) =
      schemeSectionsGroundHom K (j ≫ f) (j ⁻¹ᵁ U.unop) k from h]
    exact d.d_app k

variable [IsOpenImmersion j]

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeGroundHom_comp_appIso (U : Y.Opens) :
    schemeSectionsGroundHom K f (j ''ᵁ U) ≫ (j.appIso U).hom =
      schemeSectionsGroundHom K (j ≫ f) U := by
  rw [Scheme.Hom.appIso_hom']
  simp only [schemeSectionsGroundHom, Category.assoc, Scheme.Hom.appLE_comp_appLE]

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an open immersion the coordinate identification on every
image open respects the given ground algebra. -/
def schemeSectionOpenImmersionAlgEquiv (U : Y.Opens) :
    (schemeSectionsOver K f).obj (op (j ''ᵁ U)) ≃ₐ[K]
      (schemeSectionsOver K (j ≫ f)).obj (op U) where
  __ := (j.appIso U).commRingCatIsoToRingEquiv
  commutes' k := ConcreteCategory.congr_hom (schemeGroundHom_comp_appIso K f j U) k

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeSectionOpenImmersionAlgEquiv_natural {U V : Y.Opens} (h : V ⟶ U) :
    (((schemeSectionsOver K (j ≫ f)).map h.op).hom).comp
        (schemeSectionOpenImmersionAlgEquiv K f j U).toAlgHom =
      (schemeSectionOpenImmersionAlgEquiv K f j V).toAlgHom.comp
        ((schemeSectionsOver K f).map (j.opensFunctor.map h).op).hom := by
  apply AlgHom.ext
  intro a
  have he : X.presheaf.map (j.opensFunctor.map h).op ≫ (j.appIso V).hom =
      (j.appIso U).hom ≫ Y.presheaf.map h.op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', j.map_appLE, j.appLE_map]
  exact (ConcreteCategory.congr_hom he a).symm

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem schemeOpenImmersion_appIso_inv_natural {U V : Y.Opens} (i : V ⟶ U) :
    Y.presheaf.map i.op ≫ (j.appIso V).inv =
      (j.appIso U).inv ≫ X.presheaf.map (j.opensFunctor.map i).op := by
  apply (cancel_mono (j.appIso V).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h : X.presheaf.map (j.opensFunctor.map i).op ≫ (j.appIso V).hom =
      (j.appIso U).hom ≫ Y.presheaf.map i.op := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', j.map_appLE, j.appLE_map]
  rw [Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A derivation restricts along an open immersion by identifying
functions and module sections with those on the image open. -/
def schemeCotangentDerivationRestrict (M : X.Modules)
    (d : SchemeCotangentSheafDerivation K f M) :
    SchemeCotangentSheafDerivation K (j ≫ f) (M.restrict j) where
  d {U} := (d.d (X := op (j ''ᵁ U.unop))).comp (j.appIso U.unop).inv.hom.toAddMonoidHom
  d_mul {U} x y := by
    change d.d ((j.appIso U.unop).inv (x * y)) =
      (j.appIso U.unop).inv x • d.d ((j.appIso U.unop).inv y) +
      (j.appIso U.unop).inv y • d.d ((j.appIso U.unop).inv x)
    rw [map_mul, d.d_mul]
  d_map {U V} i x := by
    let i' := (j.opensFunctor.map i.unop).op
    have h := ConcreteCategory.congr_hom (schemeOpenImmersion_appIso_inv_natural j i.unop) x
    change (j.appIso V.unop).inv (Y.presheaf.map i x) = X.presheaf.map i' ((j.appIso U.unop).inv x) at h
    change d.d ((j.appIso V.unop).inv (Y.presheaf.map i x)) =
      M.presheaf.map i' (d.d ((j.appIso U.unop).inv x))
    rw [h]
    exact d.d_map i' ((j.appIso U.unop).inv x)
  d_app {U} k := by
    change d.d ((j.appIso U.unop).inv (schemeSectionsGroundHom K (j ≫ f) U.unop k)) = 0
    have h := (schemeGroundHom_comp_appIso K f j U.unop)
    have hr : schemeSectionsGroundHom K (j ≫ f) U.unop ≫ (j.appIso U.unop).inv =
        schemeSectionsGroundHom K f (j ''ᵁ U.unop) := by
      rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [show (j.appIso U.unop).inv (schemeSectionsGroundHom K (j ≫ f) U.unop k) =
      schemeSectionsGroundHom K f (j ''ᵁ U.unop) k from ConcreteCategory.congr_hom hr k]
    exact d.d_app k

end

end Uniruledness.AbelianCover

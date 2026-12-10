import Uniruledness.AbelianCover.SchemeCotangentAffineGround
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# The coefficient algebra of the section ring on an affine chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} [IsIntegral X]
variable (f : X ⟶ Spec (CommRingCat.of K))
variable (A : CommRingCat.{u}) [Algebra K A] (j : Spec A ⟶ X) [IsOpenImmersion j]

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ground map into the sections of an affine chart agrees with
the given ground map in the chart coordinates. -/
theorem schemeSectionsGroundHom_chart
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    schemeSectionsGroundHom K f (j ''ᵁ ⊤) =
      CommRingCat.ofHom (algebraMap K A) ≫ (affineChartCoordinates j).hom := by
  let U := j ''ᵁ (⊤ : (Spec A).Opens)
  apply (cancel_mono (j.appIso ⊤).hom).mp
  have hComp : schemeSectionsGroundHom K f U ≫ (j.appIso ⊤).hom =
      schemeSectionsGroundHom K (j ≫ f) ⊤ := by
    rw [Scheme.Hom.appIso_hom']
    unfold schemeSectionsGroundHom
    change ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appLE ⊤ (j ''ᵁ ⊤) _) ≫
        j.appLE (j ''ᵁ ⊤) ⊤ _ = _
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
  rw [hComp, hj, schemeSectionsGroundHom_affine]
  have hId : (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : (Spec A).Opens)) :=
    Subsingleton.elim _ _
  simp only [affineChartCoordinates, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, hId, Functor.map_id, Category.comp_id]
  rw [(Spec A).presheaf.map_id, (j.appIso ⊤).inv_hom_id, Category.comp_id]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine chart coordinates give an equivalence of ground
algebras with the actual structure-sheaf sections. -/
def schemeAffineChartSectionAlgEquiv
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A))) :
    A ≃ₐ[K] (schemeSectionsOver K f).obj (op (j ''ᵁ ⊤)) where
  __ := (affineChartCoordinates j).commRingCatIsoToRingEquiv
  commutes' a := by
    change (affineChartCoordinates j).hom (algebraMap K A a) = schemeSectionsGroundHom K f _ a
    exact (ConcreteCategory.congr_hom (schemeSectionsGroundHom_chart K f A j hj) a).symm

end

end Uniruledness.AbelianCover

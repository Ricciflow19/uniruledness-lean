import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Coordinates of an open affine chart in the function field
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u

variable {X : Scheme.{u}} [IsIntegral X] {A : CommRingCat.{u}}
  (f : Spec A ⟶ X) [IsOpenImmersion f]

/-- Identify affine coordinates with functions on the image of the chart. -/
noncomputable def affineChartCoordinates : A ≅ Γ(X, f ''ᵁ (⊤ : (Spec A).Opens)) :=
  (Scheme.ΓSpecIso A).symm ≪≫ (f.appIso ⊤).symm

private theorem affineChartImage_nonempty [Nonempty (Spec A)] :
    Nonempty (f ''ᵁ (⊤ : (Spec A).Opens)) := by
  obtain ⟨x⟩ : Nonempty (Spec A) := inferInstance
  exact ⟨⟨f x, ⟨x, trivial, rfl⟩⟩⟩

/-- The function-field value of a coordinate on a nonempty open affine chart. -/
noncomputable def affineChartFunctionFieldMap [Nonempty (Spec A)] : A ⟶ X.functionField := by
  letI := affineChartImage_nonempty f
  exact (affineChartCoordinates f).hom ≫ X.germToFunctionField _

theorem affineChartFunctionFieldMap_injective [Nonempty (Spec A)] :
    Function.Injective (affineChartFunctionFieldMap f) := by
  letI := affineChartImage_nonempty f
  exact (X.germToFunctionField_injective _).comp
    (ConcreteCategory.bijective_of_isIso (affineChartCoordinates f).hom).injective

/-- The germ at a point in the image of the chart. -/
noncomputable def affineChartStalkMap {x : X} (hx : x ∈ f ''ᵁ (⊤ : (Spec A).Opens)) :
    A ⟶ X.presheaf.stalk x :=
  (affineChartCoordinates f).hom ≫ X.presheaf.germ _ x hx

theorem affineChartStalkMap_functionField [Nonempty (Spec A)] {x : X}
    (hx : x ∈ f ''ᵁ (⊤ : (Spec A).Opens)) (a : A) :
    algebraMap (X.presheaf.stalk x) X.functionField (affineChartStalkMap f hx a) =
      affineChartFunctionFieldMap f a := by
  letI := affineChartImage_nonempty f
  exact X.algebraMap_germ_eq_germToFunctionField hx ((affineChartCoordinates f).hom a)

set_option backward.isDefEq.respectTransparency false in
/-- The germ in the ambient scheme pulls back to the canonical affine localization map. -/
theorem affineChartStalkMap_comp_stalkMap (y : Spec A)
    (hy : f y ∈ f ''ᵁ (⊤ : (Spec A).Opens)) :
    affineChartStalkMap f hy ≫ f.stalkMap y = StructureSheaf.toStalk A y := by
  let U := f ''ᵁ (⊤ : (Spec A).Opens)
  have hG : X.presheaf.germ U (f y) hy ≫ f.stalkMap y =
      (f.appIso ⊤).hom ≫ (Spec A).presheaf.germ ⊤ y trivial := by
    rw [f.germ_stalkMap U y hy, Scheme.Hom.appIso_hom, Category.assoc,
      (Spec A).presheaf.germ_res] <;> rfl
  unfold affineChartStalkMap
  rw [Category.assoc, hG]
  simp only [affineChartCoordinates, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Scheme.ΓSpecIso_inv]
  exact StructureSheaf.algebraMap_germ ⊤ y trivial

section Restriction

variable {B : CommRingCat.{u}} (p : A ⟶ B) [IsOpenImmersion (Spec.map p)]

private theorem affineChartComposition_image_le :
    (Spec.map p ≫ f) ''ᵁ (⊤ : (Spec B).Opens) ≤ f ''ᵁ (⊤ : (Spec A).Opens) := by
  rw [Scheme.Hom.comp_image]
  exact (f.opensFunctor.map (homOfLE le_top)).le

set_option backward.isDefEq.respectTransparency false in
private theorem affineChartAppIso_comp :
    X.presheaf.map (homOfLE (affineChartComposition_image_le f p)).op ≫
      ((Spec.map p ≫ f).appIso ⊤).hom =
    (f.appIso ⊤).hom ≫ (Spec.map p).appTop := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  let U := f ''ᵁ (⊤ : (Spec A).Opens)
  let e : (⊤ : (Spec A).Opens) ≤ f ⁻¹ᵁ U := (f.preimage_image_eq ⊤).ge
  let e' : (⊤ : (Spec B).Opens) ≤ Spec.map p ⁻¹ᵁ (⊤ : (Spec A).Opens) := by simp
  have hTop : (Spec.map p).appTop = (Spec.map p).appLE ⊤ ⊤ e' :=
    (Scheme.Hom.appLE_eq_app (Spec.map p) (U := ⊤)).symm
  exact ((congrArg (fun a : Γ(Spec A, ⊤) ⟶ Γ(Spec B, ⊤) =>
    f.appLE U ⊤ e ≫ a) hTop).trans
    (Scheme.Hom.appLE_comp_appLE (Spec.map p) f U ⊤ ⊤ e e')).symm

set_option backward.isDefEq.respectTransparency false in
theorem affineChartCoordinates_restrict :
    (affineChartCoordinates f).hom ≫
      X.presheaf.map (homOfLE (affineChartComposition_image_le f p)).op =
    p ≫ (affineChartCoordinates (Spec.map p ≫ f)).hom := by
  apply (cancel_mono ((Spec.map p ≫ f).appIso ⊤).hom).mp
  rw [Category.assoc, affineChartAppIso_comp, Category.assoc]
  simp only [affineChartCoordinates, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Scheme.ΓSpecIso_inv_naturality p).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restricting an affine coordinate does not change its value in the function field. -/
theorem affineChartFunctionFieldMap_restrict [Nonempty (Spec A)] [Nonempty (Spec B)]
    (g : Spec B ⟶ X) [IsOpenImmersion g] (hg : Spec.map p ≫ f = g) :
    p ≫ affineChartFunctionFieldMap g = affineChartFunctionFieldMap f := by
  subst g
  let U := f ''ᵁ (⊤ : (Spec A).Opens)
  let V := (Spec.map p ≫ f) ''ᵁ (⊤ : (Spec B).Opens)
  letI : Nonempty U := affineChartImage_nonempty f
  letI : Nonempty V := affineChartImage_nonempty (Spec.map p ≫ f)
  have hG : X.presheaf.map (homOfLE (affineChartComposition_image_le f p)).op ≫
      X.germToFunctionField V = X.germToFunctionField U :=
    X.presheaf.germ_res _ _ _
  change p ≫ (affineChartCoordinates (Spec.map p ≫ f)).hom ≫ X.germToFunctionField V =
    (affineChartCoordinates f).hom ≫ X.germToFunctionField U
  rw [← Category.assoc, ← affineChartCoordinates_restrict, Category.assoc, hG]

end Restriction

end Uniruledness.AppendixA

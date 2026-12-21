import Uniruledness.AbelianCover.LocalOrderLengthComparison
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# Codimension-one orders computed in the localization of an affine chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {A : CommRingCat.{u}} (f : Spec A ⟶ X) [IsOpenImmersion f] [Nonempty (Spec A)]

set_option backward.isDefEq.respectTransparency false in
/-- The stalk isomorphism of an affine chart identifies the actual
scheme order with the length of the local principal quotient. -/
theorem affineChartFunctionFieldMap_order_eq_localLength (p : Spec A)
    (hp : Order.coheight (f p) = 1) (a : A) (ha : a ≠ 0) :
    Scheme.ord (affineChartFunctionFieldMap f a) (f p) =
      ((Ring.ord (Localization.AtPrime p.asIdeal)
        (algebraMap A (Localization.AtPrime p.asIdeal) a)).toNat : ℤ) := by
  have hx : f p ∈ f ''ᵁ ⊤ := ⟨p, trivial, rfl⟩
  let g := affineChartStalkMap f hx
  let e := (asIso (f.stalkMap p) ≪≫ Spec.stalkIso A p).commRingCatIsoToRingEquiv
  have hF := affineChartStalkMap_functionField f hx a
  have hg : g a ≠ 0 := by
    intro h
    apply ha
    apply affineChartFunctionFieldMap_injective f
    rw [map_zero, ← hF]
    change algebraMap (X.presheaf.stalk (f p)) X.functionField (g a) = 0
    rw [h, map_zero]
  have he : e (g a) = algebraMap A (Localization.AtPrime p.asIdeal) a := by
    have h := affineChartStalkMap_comp_stalkMap f p hx
    change (Spec.stalkIso A p).hom (f.stalkMap p (g a)) = _
    rw [show f.stalkMap p (g a) = StructureSheaf.toStalk A p a from
      congrArg (fun k : A ⟶ (Spec A).presheaf.stalk p => k a) h]
    have h' : StructureSheaf.toStalk A p ≫ (Spec.stalkIso A p).hom =
        CommRingCat.ofHom (algebraMap A (Localization.AtPrime p.asIdeal)) := by
      rw [← StructureSheaf.algebraMap_germ ⊤ p trivial, ← Scheme.ΓSpecIso_inv, Category.assoc]
      change (Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.germ ⊤ p trivial ≫ (Spec.stalkIso A p).hom = _
      rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
    exact congrArg (fun k : A ⟶ CommRingCat.of (Localization.AtPrime p.asIdeal) => k a) h'
  rw [← hF, schemeOrder_algebraMap_eq_localLength (f p) hp (g a) hg,
    ringOrder_ringEquiv e, he]

end

end Uniruledness.AbelianCover

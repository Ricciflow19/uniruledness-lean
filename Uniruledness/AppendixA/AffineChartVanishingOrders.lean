import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Uniruledness.AppendixA.AffineChartFunctionField

/-!
# Orders of vanishing computed in an open affine chart
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {A : CommRingCat.{u}} (f : Spec A ⟶ X) [IsOpenImmersion f] [Nonempty (Spec A)]

set_option backward.isDefEq.respectTransparency false in
/-- A coordinate has order zero at a chart point outside its zero locus. -/
theorem affineChartFunctionFieldMap_order_eq_zero (p : Spec A) (z : A) (h : z ∉ p.asIdeal) :
    Scheme.ord (affineChartFunctionFieldMap f z) (f p) = 0 := by
  have hx : f p ∈ f ''ᵁ ⊤ := ⟨p, trivial, rfl⟩
  let g := affineChartStalkMap f hx
  have hg : f.stalkMap p (g z) = StructureSheaf.toStalk A p z :=
    congrArg (fun k : A ⟶ (Spec A).presheaf.stalk p => k z)
      (affineChartStalkMap_comp_stalkMap f p hx)
  have hLoc : IsUnit (StructureSheaf.toStalk A p z) := by
    let _ : Algebra A ((Spec A).presheaf.stalk p) := StructureSheaf.stalkAlgebra A p
    let _ : IsLocalization.AtPrime ((Spec A).presheaf.stalk p) p.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk A p
    exact IsLocalization.map_units ((Spec A).presheaf.stalk p) (⟨z, h⟩ : p.asIdeal.primeCompl)
  have hUnit : IsUnit (g z) := (isUnit_map_iff (f.stalkMap p).hom _).mp (hg.symm ▸ hLoc)
  exact (congrArg (fun w : X.functionField => Scheme.ord w (f p))
    (affineChartStalkMap_functionField f hx z)).symm.trans
      (Scheme.ord_algebraMap_eq_zero_of_isUnit hUnit)

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero local generator of the maximal ideal at an affine
point is a uniformizer at that point. -/
theorem affineChartFunctionFieldMap_order_eq_one_of_stalk_generator [IsDomain A]
    (p : Spec A) (z : A) (hz : z ≠ 0)
    (hMax : IsLocalRing.maximalIdeal ((Spec A).presheaf.stalk p) =
      Ideal.span {StructureSheaf.toStalk A p z}) :
    Scheme.ord (affineChartFunctionFieldMap f z) (f p) = 1 := by
  let x := f p
  let S := (Spec A).presheaf.stalk p
  let _ : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion f
  let _ : Algebra A S := StructureSheaf.stalkAlgebra A p
  let _ : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk A p
  let _ : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p.asIdeal
  have hx : x ∈ f ''ᵁ ⊤ := ⟨p, trivial, rfl⟩
  let g := affineChartStalkMap f hx
  let e := (asIso (f.stalkMap p)).commRingCatIsoToRingEquiv
  let v := StructureSheaf.toStalk A p z
  have he : e (g z) = v :=
    congrArg (fun k : A ⟶ S => k z) (affineChartStalkMap_comp_stalkMap f p hx)
  have hg : g z ≠ 0 := by
    intro h
    apply hz
    apply affineChartFunctionFieldMap_injective f
    have hF := affineChartStalkMap_functionField f hx z
    change algebraMap (X.presheaf.stalk x) X.functionField (g z) =
      affineChartFunctionFieldMap f z at hF
    rw [h, map_zero] at hF
    exact hF.symm.trans (affineChartFunctionFieldMap f).hom.map_zero.symm
  have hv : v ≠ 0 := by
    intro h
    apply hg
    apply e.injective
    rw [he, h, map_zero]
  have hNotField : ¬ IsField S := by
    intro h
    have H := (IsLocalRing.isField_iff_maximalIdeal_eq (R := S)).mp h
    have hm : v ∈ IsLocalRing.maximalIdeal S := hMax.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    exact hv (Ideal.mem_bot.mp (H ▸ hm))
  have hPrincipal : (IsLocalRing.maximalIdeal S).IsPrincipal := ⟨⟨v, hMax⟩⟩
  let _ : IsDiscreteValuationRing S :=
    ((IsDiscreteValuationRing.TFAE (R := S) hNotField).out 5 1).mp hPrincipal
  let _ : IsDiscreteValuationRing (X.presheaf.stalk x) :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  have hI : Irreducible (g z) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mp
      (he.symm ▸ IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (R := S) v hv hMax)
  have hF := affineChartStalkMap_functionField f hx z
  exact (congrArg (fun w : X.functionField => Scheme.ord w x) hF).symm.trans
    (Scheme.ord_algebraMap_irreducible hI)


set_option backward.isDefEq.respectTransparency false in
/-- A nonzero generator of an affine prime ideal is a uniformizer at that point. -/
theorem affineChartFunctionFieldMap_order_eq_one [IsDomain A] (p : Spec A) (z : A)
    (hz : z ≠ 0) (hp : p.asIdeal = Ideal.span {z}) :
    Scheme.ord (affineChartFunctionFieldMap f z) (f p) = 1 := by
  let S := (Spec A).presheaf.stalk p
  letI : Algebra A S := StructureSheaf.stalkAlgebra A p
  letI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk A p
  letI : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p.asIdeal
  apply affineChartFunctionFieldMap_order_eq_one_of_stalk_generator f p z hz
  have h := (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S).symm
  rw [hp] at h
  exact h.trans (by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun a : S => Ideal.span {a}) (StructureSheaf.stalkAlgebra_map (R := A) p z))


set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- At the codimension-one points of the chart, a prime generator is the indicator of its prime. -/
theorem affineChartFunctionFieldMap_order_eq_indicator [IsDomain A] (p q : Spec A)
    (z : A) (hz : Prime z) (hp : p.asIdeal = Ideal.span {z}) (hq : coheight q = 1) :
    Scheme.ord (affineChartFunctionFieldMap f z) (f q) = if q = p then 1 else 0 := by
  split_ifs with h
  · subst q
    exact affineChartFunctionFieldMap_order_eq_one f p z hz.ne_zero hp
  · apply affineChartFunctionFieldMap_order_eq_zero f q z
    intro hmem
    let _ : q.asIdeal.IsPrime := q.isPrime
    have hd : q.asIdeal.height = 1 := (idealHeight_eq_coheight A q).trans hq
    exact h (PrimeSpectrum.ext ((Ideal.eq_span_singleton_of_height_eq_one hd hmem hz).trans hp.symm))

end Uniruledness.AppendixA

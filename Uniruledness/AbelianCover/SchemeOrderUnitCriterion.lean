import Uniruledness.AbelianCover.SchemeLocalSpectrumOrders

/-!
# Zero order of a regular nonzero germ
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Order

noncomputable section

universe u

variable {R : Type u} [CommRing R]

/-- A principal quotient of length zero means that its generator is
a unit. -/
theorem ringOrder_eq_zero_iff_isUnit (a : R) : Ring.ord R a = 0 ↔ IsUnit a := by
  constructor
  · intro h
    have hS : Subsingleton (R ⧸ Ideal.span {a}) := Module.length_eq_zero_iff.mp h
    have hOne : (Ideal.Quotient.mk (Ideal.span {a})) 1 = 0 := hS.elim _ _
    exact Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp hOne))
  · exact Ring.ord_of_isUnit

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- At a codimension-one point, a regular nonzero germ has zero
scheme order precisely when it is a unit in the actual local ring. -/
theorem schemeOrder_regular_eq_zero_iff_isUnit (x : X) (hx : coheight x = 1)
    (a : X.presheaf.stalk x) (ha : a ≠ 0) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) x = 0 ↔ IsUnit a := by
  let R := X.presheaf.stalk x
  letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  have hFin : Ring.ord R a ≠ ⊤ := Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  rw [schemeOrder_algebraMap_eq_localLength x hx a ha,← ringOrder_eq_zero_iff_isUnit a]
  constructor
  · intro h
    have hN : (Ring.ord R a).toNat = 0 := by exact_mod_cast h
    rw [← ENat.natCast_toNat hFin,hN]
    rfl
  · intro h
    rw [h]
    rfl

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular germ vanishes at a height-one prime of the local
spectrum exactly when its actual scheme order there is nonzero. -/
theorem schemeLocalSpectrum_element_order_ne_zero_iff_mem
    (x : X) (p : PrimeSpectrum (X.presheaf.stalk x)) (hp : p.asIdeal.height = 1)
    (a : X.presheaf.stalk x) (ha : a ≠ 0) :
    Scheme.ord (algebraMap (X.presheaf.stalk x) X.functionField a) (X.fromSpecStalk x p) ≠ 0 ↔
      a ∈ p.asIdeal := by
  let R := X.presheaf.stalk x
  let y := X.fromSpecStalk x p
  let h := schemeLocalSpectrum_specializes x p
  let e := schemeLocalSpectrum_stalkEquiv x p
  let b := X.presheaf.stalkSpecializes h a
  have hY : coheight y = 1 := (schemeLocalSpectrum_height x p).symm.trans hp
  have hb : b ≠ 0 := by
    intro hz
    have hMap := schemeStalkSpecializes_functionField h a
    change algebraMap (X.presheaf.stalk y) X.functionField b = _ at hMap
    rw [hz,map_zero] at hMap
    exact ha ((IsFractionRing.injective _ X.functionField) (hMap.symm.trans (map_zero _).symm))
  have hUnit : IsUnit b ↔ a ∉ p.asIdeal := by
    have hEq : e b = algebraMap R (Localization.AtPrime p.asIdeal) a :=
      schemeLocalSpectrum_stalkEquiv_specializes x p a
    have hLoc : IsUnit (algebraMap R (Localization.AtPrime p.asIdeal) a) ↔ a ∉ p.asIdeal :=
      IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal) p.asIdeal a
    exact (isUnit_map_iff e b).symm.trans (hEq.symm ▸ hLoc)
  rw [← schemeStalkSpecializes_functionField h a]
  change Scheme.ord (algebraMap (X.presheaf.stalk y) X.functionField b) y ≠ 0 ↔ a ∈ p.asIdeal
  exact (not_congr ((schemeOrder_regular_eq_zero_iff_isUnit y hY b hb).trans hUnit)).trans not_not

end

end Uniruledness.AbelianCover

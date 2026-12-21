import Uniruledness.AbelianCover.RationalFunctionUnitLocus
import Uniruledness.AbelianCover.ClosedImmersionLocalSpectrum

/-!
# Restrict a rational function that is a unit at the generic image
of an integral closed subscheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order

noncomputable section

universe u

variable {X C : Scheme.{u}} [IsIntegral X] [IsIntegral C]
    (c : C ⟶ X) (v : X.functionField)
    (h : rationalFunctionUnitAt v (c (genericPoint C)))

include h in
/-- The restriction is a nonzero rational function on the integral
closed subscheme, computed by mapping the local unit at its generic
image to its function field. -/
def rationalFunctionClosedRestriction : C.functionField :=
  algebraMap (C.presheaf.stalk (genericPoint C)) C.functionField
    (c.stalkMap (genericPoint C) (h.choose : X.presheaf.stalk (c (genericPoint C))))

theorem rationalFunctionClosedRestriction_ne_zero :
    rationalFunctionClosedRestriction c v h ≠ 0 := by
  unfold rationalFunctionClosedRestriction
  exact ((h.choose.isUnit.map (c.stalkMap (genericPoint C)).hom).map
    (algebraMap (C.presheaf.stalk (genericPoint C)) C.functionField)).ne_zero

variable [IsLocallyNoetherian X] [IsLocallyNoetherian C]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A local numerator and denominator representing the original
rational function restrict to the same quotient on the integral
subscheme whenever their images there are nonzero. -/
theorem rationalFunctionClosedRestriction_eq_local_ratio
    (z : C) (a b : X.presheaf.stalk (c z))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : algebraMap (X.presheaf.stalk (c z)) X.functionField a /
      algebraMap (X.presheaf.stalk (c z)) X.functionField b = v)
    (hB : c.stalkMap z b ≠ 0) :
    rationalFunctionClosedRestriction c v h =
      algebraMap (C.presheaf.stalk z) C.functionField (c.stalkMap z a) /
        algebraMap (C.presheaf.stalk z) C.functionField (c.stalkMap z b) := by
  let x₀ := genericPoint C
  have hGen : x₀ ⤳ z := (genericPoint_spec C).specializes (Set.mem_univ z)
  let hGenX : c x₀ ⤳ c z := hGen.map c.continuous
  let u := h.choose
  have hU : algebraMap (X.presheaf.stalk (c x₀)) X.functionField (u : X.presheaf.stalk (c x₀)) = v :=
    h.choose_spec
  let a₀ := X.presheaf.stalkSpecializes hGenX a
  let b₀ := X.presheaf.stalkSpecializes hGenX b
  have hbF : algebraMap (X.presheaf.stalk (c z)) X.functionField b ≠ 0 :=
    fun h => hb (IsFractionRing.injective _ X.functionField (h.trans (map_zero _).symm))
  have hEq : a₀ = (u : X.presheaf.stalk (c x₀)) * b₀ := by
    apply IsFractionRing.injective (X.presheaf.stalk (c x₀)) X.functionField
    rw [map_mul,hU]
    change algebraMap (X.presheaf.stalk (c x₀)) X.functionField (X.presheaf.stalkSpecializes hGenX a) =
      v * algebraMap (X.presheaf.stalk (c x₀)) X.functionField (X.presheaf.stalkSpecializes hGenX b)
    rw [schemeStalkSpecializes_functionField hGenX a,schemeStalkSpecializes_functionField hGenX b]
    exact (div_eq_iff hbF).mp hc
  have hMap := congrArg (fun r => algebraMap (C.presheaf.stalk x₀) C.functionField
    (c.stalkMap x₀ r)) hEq
  change algebraMap (C.presheaf.stalk x₀) C.functionField (c.stalkMap x₀ a₀) =
    algebraMap (C.presheaf.stalk x₀) C.functionField (c.stalkMap x₀ ((u : X.presheaf.stalk (c x₀))*b₀))
    at hMap
  rw [map_mul,map_mul] at hMap
  have hCompat (t : X.presheaf.stalk (c z)) :
      algebraMap (C.presheaf.stalk x₀) C.functionField
        (c.stalkMap x₀ (X.presheaf.stalkSpecializes hGenX t)) =
      algebraMap (C.presheaf.stalk z) C.functionField (c.stalkMap z t) := by
    have hp := c.stalkSpecializes_stalkMap_apply x₀ z hGen t
    change c.stalkMap x₀ (X.presheaf.stalkSpecializes hGenX t) =
      C.presheaf.stalkSpecializes hGen (c.stalkMap z t) at hp
    rw [hp]
    have hField := schemeStalkSpecializes_functionField hGen (c.stalkMap z t)
    have hRefl : x₀ ⤳ x₀ := specializes_iff_mem_closure.mpr (subset_closure (Set.mem_singleton _))
    change C.presheaf.stalkSpecializes hRefl
      (C.presheaf.stalkSpecializes hGen (c.stalkMap z t)) = _ at hField
    rw [TopCat.Presheaf.stalkSpecializes_refl,ConcreteCategory.id_apply] at hField
    change C.presheaf.stalkSpecializes hGen (c.stalkMap z t) = _
    exact hField
  change _ = rationalFunctionClosedRestriction c v h *
    algebraMap (C.presheaf.stalk x₀) C.functionField (c.stalkMap x₀ b₀) at hMap
  change algebraMap (C.presheaf.stalk x₀) C.functionField
    (c.stalkMap x₀ (X.presheaf.stalkSpecializes hGenX a)) = _ at hMap
  rw [hCompat a] at hMap
  change _ = rationalFunctionClosedRestriction c v h *
    algebraMap (C.presheaf.stalk x₀) C.functionField
      (c.stalkMap x₀ (X.presheaf.stalkSpecializes hGenX b)) at hMap
  rw [hCompat b] at hMap
  have hB' : algebraMap (C.presheaf.stalk z) C.functionField (c.stalkMap z b) ≠ 0 :=
    fun h => hB (IsFractionRing.injective _ C.functionField (h.trans (map_zero _).symm))
  exact ((div_eq_iff hB').mpr hMap).symm

variable [IsClosedImmersion c]

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order of the restriction at a codimension-one point of the
closed subscheme is the difference of its numerator and denominator
orders in the ambient prime quotient local ring. -/
theorem rationalFunctionClosedRestriction_order
    (z : C) (hz : coheight z = 1) (a b : X.presheaf.stalk (c z))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hRatio : algebraMap (X.presheaf.stalk (c z)) X.functionField a /
      algebraMap (X.presheaf.stalk (c z)) X.functionField b = v)
    (ha' : a ∉ (closedImmersionStalkPrime c z).asIdeal)
    (hb' : b ∉ (closedImmersionStalkPrime c z).asIdeal) :
    Scheme.ord (rationalFunctionClosedRestriction c v h) z =
      primeQuotientElementOrder (closedImmersionStalkPrime c z) a -
        primeQuotientElementOrder (closedImmersionStalkPrime c z) b := by
  have hNonzero (r : X.presheaf.stalk (c z)) (hr : r ∉ (closedImmersionStalkPrime c z).asIdeal) :
      algebraMap (C.presheaf.stalk z) C.functionField (c.stalkMap z r) ≠ 0 :=
    fun h => hr (IsFractionRing.injective _ C.functionField (h.trans (map_zero _).symm))
  rw [rationalFunctionClosedRestriction_eq_local_ratio c v h z a b ha hb hRatio hb',
    Scheme.ord_div _ (hNonzero a ha') (hNonzero b hb'),
    closedImmersionStalkQuotient_element_order c z hz a ha',
    closedImmersionStalkQuotient_element_order c z hz b hb']
  rfl

end

end Uniruledness.AbelianCover

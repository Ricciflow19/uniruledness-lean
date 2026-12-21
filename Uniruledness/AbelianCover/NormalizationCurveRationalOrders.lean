import Uniruledness.AbelianCover.NormalizationCurveSectionOrders

/-!
# Orders of rational functions on the normalization of an integral curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
variable (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]
variable [IsLocallyNoetherian (fieldNormalization X X.functionField)]

include K g in
set_option maxRecDepth 5120 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order of a rational function at any point of an integral
curve equals the sum of the orders at points of its normalization
over that point. -/
theorem normalizationCurve_rational_order_sum
    (hDim : ∀ x : X, coheight x ≤ 1)
    (U₀ : X.Opens) (hU₀ : IsAffineOpen U₀) [Nonempty U₀]
    (v : X.functionField) (x : X) :
    let f := fieldNormalizationMap X X.functionField
    let E := fieldNormalizationFunctionFieldEquiv X X.functionField U₀ hU₀
    Scheme.ord v x = ∑ᶠ y : f ⁻¹' {x}, Scheme.ord (E.symm v) y.val := by
  classical
  let F := X.functionField
  let N := fieldNormalization X F
  let f := fieldNormalizationMap X F
  let E := fieldNormalizationFunctionFieldEquiv X F U₀ hU₀
  letI : IsFinite f := finiteTypeNormalizationMap_finite K g
  change Scheme.ord v x = ∑ᶠ y : f ⁻¹' {x}, Scheme.ord (E.symm v) y.val
  by_cases hv : v = 0
  · simp [hv]
  by_cases hx : x = genericPoint X
  · have hx₀ : coheight x = 0 := coheight_eq_zero.mpr
      (fun y _ => hx.symm ▸ integralScheme_le_genericPoint X y)
    rw [Scheme.ord_eq_zero_of_coheight_neq_one (hx₀ ▸ zero_ne_one) v]
    symm
    have hzero (y : f ⁻¹' {x}) : Scheme.ord (E.symm v) y.val = 0 := by
      have hy₀ : coheight y.val = 0 := by
        have h := finiteSchemeMap_coheight_le f y.val
        have hyx : f y.val = x := y.property
        rw [hyx,hx₀] at h
        exact le_antisymm h bot_le
      exact Scheme.ord_eq_zero_of_coheight_neq_one (hy₀ ▸ zero_ne_one) _
    simp only [hzero,finsum_zero]
  · obtain ⟨_,⟨U,hU,rfl⟩,hxU,_⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hRange : x ∈ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      exact hxU
    obtain ⟨q,rfl⟩ := hRange
    let x := hU.fromSpec q
    letI : Nonempty U := ⟨⟨x,affineOpen_fromSpec_mem hU q⟩⟩
    let A := Γ(X,U)
    letI : Algebra A F := (X.germToFunctionField U).hom.toAlgebra
    letI : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
    obtain ⟨a,b,hb,hvab⟩ := IsFractionRing.div_surjective A v
    have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have ha : a ≠ 0 := by
      intro h
      apply hv
      rw [← hvab,h,map_zero,zero_div]
    let av := X.germToFunctionField U a
    let bv := X.germToFunctionField U b
    have hav : av ≠ 0 := fun h => ha ((X.germToFunctionField_injective U) (h.trans (map_zero _).symm))
    have hbv : bv ≠ 0 := fun h => hb' ((X.germToFunctionField_injective U) (h.trans (map_zero _).symm))
    have he : E = fieldNormalizationFunctionFieldEquiv X F U hU :=
      fieldNormalizationFunctionFieldEquiv_eq X F U₀ U hU₀ hU
    have haSum := normalizationCurve_section_order_sum K g hDim U hU q hx a ha
    have hbSum := normalizationCurve_section_order_sum K g hDim U hU q hx b hb'
    change Scheme.ord av x = ∑ᶠ y : f ⁻¹' {x}, Scheme.ord
      ((fieldNormalizationFunctionFieldEquiv X F U hU).symm av) y.val at haSum
    change Scheme.ord bv x = ∑ᶠ y : f ⁻¹' {x}, Scheme.ord
      ((fieldNormalizationFunctionFieldEquiv X F U hU).symm bv) y.val at hbSum
    rw [← he] at haSum hbSum
    have hdiv : v = av / bv := hvab.symm
    have hEav : E.symm av ≠ 0 := fun h => hav (E.symm.injective (h.trans (map_zero _).symm))
    have hEbv : E.symm bv ≠ 0 := fun h => hbv (E.symm.injective (h.trans (map_zero _).symm))
    change Scheme.ord v x = ∑ᶠ y : f ⁻¹' {x}, Scheme.ord (E.symm v) y.val
    rw [hdiv, Scheme.ord_div x hav hbv, haSum, hbSum, map_div₀]
    simp_rw [Scheme.ord_div _ hEav hEbv]
    letI : Finite (f ⁻¹' {x}) := (f.finite_preimage_singleton x).to_subtype
    letI : Fintype (f ⁻¹' {x}) := Fintype.ofFinite _
    simp only [finsum_eq_sum_of_fintype, Finset.sum_sub_distrib]

end

end Uniruledness.AbelianCover

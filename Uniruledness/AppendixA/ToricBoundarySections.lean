import Uniruledness.AppendixA.AffineChartVanishingOrders
import Uniruledness.AppendixA.ToricBoundaryPrimes
import Uniruledness.AppendixA.ToricSectionWeilDivisors

/-!
# Canonical toric boundary sections
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

variable (K : Type u) [Field K]

local instance boundarySection_integral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance boundarySection_noetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

local instance boundarySection_chartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

local instance boundarySection_chartIntegral (i : MaximalChart) :
    IsIntegral (faceScheme K (chartFacets i)) := faceScheme_isIntegral K _

private theorem rayExponent_eq_boundaryCharacter (i : MaximalChart) (a : Fin 6) :
    (rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) a : Character) =
      divisorLocalCharacter (boundaryDivisor a) i := by
  apply character_eq_of_chartPairings_eq i
  intro b hb
  rw [rayExponent_pairing Finset.Subset.rfl a hb, divisorLocalCharacter_pairing _ i hb]
  simp [boundaryDivisor, eq_comm]

private theorem rayEquation_sectionOnTorus (i : MaximalChart) (a : Fin 6) :
    sectionOnTorus K (boundaryDivisor a) i (chartFacets i)
        (rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a) =
      AddMonoidAlgebra.single 0 1 := by
  rw [rayEquation, sectionOnTorus_single]
  change AddMonoidAlgebra.single
      ((rayExponent (Finset.Subset.rfl : chartFacets i ⊆ _) a : Character) -
        divisorLocalCharacter (boundaryDivisor a) i) 1 = _
  rw [rayExponent_eq_boundaryCharacter, sub_self]

/-- The canonical section has the ray equation in each chart and Laurent expansion one. -/
noncomputable def canonicalBoundarySection (a : Fin 6) :
    (divisorUnitCocycle K (boundaryDivisor a)).Section where
  onChart i := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  compatible i j := by
    let d := boundaryDivisor a
    let s := chartOverlap i j
    let hi : s ⊆ chartFacets i := Finset.inter_subset_left
    let hj : s ⊆ chartFacets j := Finset.inter_subset_right
    change (divisorTransition K d hi hj : ChartRing K s) *
        restrictChartRing K hj (rayEquation K Finset.Subset.rfl a) =
      restrictChartRing K hi (rayEquation K Finset.Subset.rfl a)
    apply sectionOnTorus_injective K d i s
    simp only [sectionOnTorus_transition K d hi hj, sectionOnTorus_restrict K d j hj,
      sectionOnTorus_restrict K d i hi, d, rayEquation_sectionOnTorus]

private theorem canonicalBoundarySection_nonzero (a : Fin 6) :
    ∃ i, (canonicalBoundarySection K a).onChart i ≠ 0 :=
  ⟨0, AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero⟩

/-- Cartier equations for the canonical section of a ray boundary. -/
noncomputable def toricBoundaryCartierEquations (a : Fin 6) :
    RationalCartierEquations (toricScheme K) MaximalChart :=
  toricSectionCartierEquations K (canonicalBoundarySection K a) (canonicalBoundarySection_nonzero K a)

set_option backward.isDefEq.respectTransparency false in
/-- The boundary section has no order of vanishing away from its boundary. -/
theorem toricBoundaryCycle_apply_eq_zero_of_notMem (a : Fin 6) (x : toricScheme K)
    (hx : x ∉ rayBoundarySet K a) : (toricBoundaryCartierEquations K a).toCycle x = 0 := by
  obtain ⟨i, y, rfl⟩ := maximalCharts_jointlySurjective K x
  let A := CommRingCat.of (ChartRing K (chartFacets i))
  let f : Spec A ⟶ toricScheme K := maximalChartInclusion K i
  let z := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let D := toricBoundaryCartierEquations K a
  have hy : f y ∈ D.opens i := ⟨y, trivial, rfl⟩
  have hn : z ∉ (y : PrimeSpectrum A).asIdeal := by
    intro h
    apply hx
    apply (maximalChartInclusion_mem_rayBoundarySet_iff K a i y).mpr
    change {z} ⊆ ((y : PrimeSpectrum A).asIdeal : Set A)
    exact Set.singleton_subset_iff.mpr h
  change D.toCycle (f y) = 0
  rw [D.toCycle_apply hy]
  exact affineChartFunctionFieldMap_order_eq_zero f y z hn

/-- The cycle of the boundary section can only be supported on its codimension-one generic point. -/
theorem toricBoundaryCycle_support_subset (a : Fin 6) :
    (toricBoundaryCartierEquations K a).toCycle.support ⊆ {toricRayPrime K a} := by
  intro x hx
  let D := toricBoundaryCartierEquations K a
  change D.toCycle x ≠ 0 at hx
  have hb : x ∈ rayBoundarySet K a := by
    by_contra hn
    exact hx (toricBoundaryCycle_apply_eq_zero_of_notMem K a x hn)
  have hp : D.toCycle.IsWeilDivisor :=
    AlgebraicCycle.mem_weilDivisors.mp D.toWeilDivisor.property
  have hc : coheight x = 1 := hp.coheight_eq_one hx
  have hs : toricRayPrime K a ⤳ x :=
    specializes_iff_mem_closure.mpr ((toricRayPrime_closure K a).symm ▸ hb)
  change x = toricRayPrime K a
  by_contra hne
  have hlt : x < toricRayPrime K a := by
    apply lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hs)
    intro he
    exact hne ((Scheme.le_iff_specializes.mp he).antisymm hs).eq
  have h := Order.coheight_add_one_le hlt
  rw [toricRayPrime_coheight, hc] at h
  norm_num at h

set_option backward.isDefEq.respectTransparency false in
private theorem chartRayEquation_order (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) :
    Scheme.ord (affineChartFunctionFieldMap (maximalChartInclusion K i)
      (rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a))
      (maximalChartInclusion K i (chartRayPrime K i a ha)) = 1 := by
  exact affineChartFunctionFieldMap_order_eq_one (maximalChartInclusion K i)
    (chartRayPrime K i a ha) _ (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero) rfl

/-- The canonical section vanishes to order one at the generic point of its ray. -/
theorem toricBoundaryCycle_apply_rayPrime (a : Fin 6) :
    (toricBoundaryCartierEquations K a).toCycle (toricRayPrime K a) = 1 := by
  let i := (exists_maximalChart_ray a).choose
  let ha : a ∈ chartFacets i := (exists_maximalChart_ray a).choose_spec
  let p := chartRayPrime K i a ha
  let D := toricBoundaryCartierEquations K a
  let x := maximalChartInclusion K i p
  have hx : x ∈ D.opens i := ⟨p, trivial, rfl⟩
  change D.toCycle x = 1
  rw [D.toCycle_apply hx]
  exact chartRayEquation_order K i a ha

open Classical in
/-- The Weil cycle of the canonical boundary section is the corresponding prime divisor. -/
theorem toricBoundaryCycle_eq_single (a : Fin 6) :
    (toricBoundaryCartierEquations K a).toCycle =
      Function.locallyFinsuppWithin.single (toricRayPrime K a) (1 : ℤ) := by
  classical
  apply Function.locallyFinsuppWithin.ext
  intro x
  by_cases hx : x = toricRayPrime K a
  · subst x
    simp [toricBoundaryCycle_apply_rayPrime]
  · have hz : (toricBoundaryCartierEquations K a).toCycle x = 0 := by
      by_contra h
      exact hx (toricBoundaryCycle_support_subset K a h)
    simp [hz, hx]

/-- A ray prime as a Weil divisor with coefficient one. -/
noncomputable def toricRayWeilDivisor (a : Fin 6) : AlgebraicCycle.weilDivisors (toricScheme K) ℤ := by
  classical
  exact ⟨Function.locallyFinsuppWithin.single (toricRayPrime K a) 1,
    AlgebraicCycle.isWeilDivisor_single (toricRayPrime_coheight K a) 1⟩

theorem toricBoundaryWeilDivisor_eq (a : Fin 6) :
    (toricBoundaryCartierEquations K a).toWeilDivisor = toricRayWeilDivisor K a := by
  classical
  apply Subtype.ext
  exact toricBoundaryCycle_eq_single K a

/-- The Cartier class of the boundary ray maps to its geometric prime Weil class. -/
theorem toricCocycleWeilClass_boundary (a : Fin 6) :
    toricCocycleWeilClass K (divisorUnitCocycle K (boundaryDivisor a)) =
      QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range
        (toricRayWeilDivisor K a) :=
  (toricSection_weilClass_eq_cocycle K (canonicalBoundarySection K a)
    (canonicalBoundarySection_nonzero K a)).symm.trans
      (congrArg (QuotientAddGroup.mk' (principalWeilDivisor (X := toricScheme K)).range)
        (toricBoundaryWeilDivisor_eq K a))

end Uniruledness.AppendixA

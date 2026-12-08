import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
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
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
  let g := affineChartStalkMap f hy
  have hg : f.stalkMap y (g z) = StructureSheaf.toStalk A y z :=
    congrArg (fun m : A ⟶ (Spec A).presheaf.stalk y => m z) (affineChartStalkMap_comp_stalkMap f y hy)
  have hLoc : IsUnit (StructureSheaf.toStalk A y z) := by
    let _ : Algebra A ((Spec A).presheaf.stalk y) := StructureSheaf.stalkAlgebra A y
    let _ : IsLocalization.AtPrime ((Spec A).presheaf.stalk y) (y : PrimeSpectrum A).asIdeal :=
      StructureSheaf.IsLocalization.to_stalk A y
    exact IsLocalization.map_units ((Spec A).presheaf.stalk y)
      (⟨z, hn⟩ : (y : PrimeSpectrum A).asIdeal.primeCompl)
  have hUnit : IsUnit (g z) := (isUnit_map_iff (f.stalkMap y).hom _).mp (hg.symm ▸ hLoc)
  have hEq : (D.equation i : (toricScheme K).functionField) =
      algebraMap ((toricScheme K).presheaf.stalk (f y)) (toricScheme K).functionField (g z) :=
    (toricSectionCartierEquations_equation K (canonicalBoundarySection K a) _ i).trans
      (affineChartStalkMap_functionField f hy z).symm
  change D.toCycle (f y) = 0
  rw [D.toCycle_apply hy, hEq]
  exact Scheme.ord_algebraMap_eq_zero_of_isUnit hUnit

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
  let X := toricScheme K
  let A := CommRingCat.of (ChartRing K (chartFacets i))
  let f : Spec A ⟶ X := maximalChartInclusion K i
  let p : Spec A := chartRayPrime K i a ha
  let x := f p
  let S := (Spec A).presheaf.stalk p
  let z := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i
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
  have hz : z ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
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
  have hMax : IsLocalRing.maximalIdeal S = Ideal.span {v} := by
    have h := (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S).symm
    change IsLocalRing.maximalIdeal S =
      (Ideal.span {z}).map (StructureSheaf.toStalk A p).hom at h
    exact h.trans (by rw [Ideal.map_span, Set.image_singleton])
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

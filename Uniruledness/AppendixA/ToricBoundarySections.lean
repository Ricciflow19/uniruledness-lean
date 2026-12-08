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

end Uniruledness.AppendixA

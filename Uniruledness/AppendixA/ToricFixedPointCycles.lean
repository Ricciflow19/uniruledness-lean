import Uniruledness.AppendixA.FixedIntersections
import Uniruledness.AppendixA.WallPrincipalDivisors

/-!
# Zero-cycle relations from the torus-invariant wall curves
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (K : Type u) [Field K]

local instance fixedCycle_wallIntegral (w : WallIndex) :
    IsIntegral (wallCurve K w) := wallCurve_isIntegral K w

local instance fixedCycle_wallNoetherian (w : WallIndex) : IsNoetherian (wallCurve K w) := by
  let _ := wallStructureMap_locallyOfFiniteType K w
  let _ := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K w)
  let _ := wallCurve_compactSpace K w
  exact AlgebraicGeometry.IsNoetherian.mk

local instance fixedCycle_wallClosed (w : WallIndex) :
    IsClosedImmersion (wallCurveInclusion K w) := wallCurveInclusion_isClosedImmersion K w

/-- The fixed point corresponding to a maximal cone. -/
noncomputable def toricFixedPoint (i : MaximalChart) : toricScheme K :=
  let e := (maximalBoundaryIntersection_spec K i).choose
  boundaryIntersectionInclusion K (chartFacets i) (e.inv ⟨⊥, Ideal.isPrime_bot⟩)

theorem maximalBoundaryIntersection_range (i : MaximalChart) :
    Set.range (boundaryIntersectionInclusion K (chartFacets i)) = {toricFixedPoint K i} := by
  let e := (maximalBoundaryIntersection_spec K i).choose
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    apply Set.mem_singleton_iff.mpr
    apply congrArg (boundaryIntersectionInclusion K (chartFacets i))
    apply e.hom.isOpenEmbedding.injective
    exact Subsingleton.elim _ _
  · rintro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩

theorem toricFixedPoint_isClosed (i : MaximalChart) : IsClosed ({toricFixedPoint K i} : Set (toricScheme K)) := by
  rw [← maximalBoundaryIntersection_range]
  let _ := boundaryIntersectionInclusion_isClosedImmersion K (chartFacets i)
  exact (boundaryIntersectionInclusion K (chartFacets i)).isClosedEmbedding.isClosed_range

set_option backward.isDefEq.respectTransparency false in
/-- The origins of the wall charts map to the fixed points of the adjacent maximal cones. -/
theorem wallEndpoint_eq_fixedPoint (w : WallIndex) (e : Fin 2) :
    wallCurveInclusion K w (wallEndpoint K w e) = toricFixedPoint K (wallChart w e) := by
  let i := wallChart w e
  let x := wallCurveInclusion K w (wallEndpoint K w e)
  have hx : x = maximalChartInclusion K i (wallChartMap K w e (wallChartOrigin K)) :=
    congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ toricScheme K =>
      f (wallChartOrigin K)) (wallAffineChart_comp K w e)
  change x = toricFixedPoint K i
  apply Set.mem_singleton_iff.mp
  rw [← maximalBoundaryIntersection_range, boundaryIntersectionInclusion_range]
  intro a ha
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  rw [hx, maximalChartInclusion_mem_rayBoundarySet_iff]
  let z := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)
  change wallChartMap K w e (wallChartOrigin K) ∈ PrimeSpectrum.zeroLocus ({z} : Set (ChartRing K (chartFacets i)))
  rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change wallChartEvaluation K w e (rayEquation K
    (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i k)) ∈ Ideal.span {(Polynomial.X : Polynomial K)}
  rw [wallChartEvaluation_rayEquation]
  split
  · exact Ideal.subset_span (Set.mem_singleton _)
  · exact zero_mem _

private theorem residueDegree_one_closedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsClosedImmersion f] (x : X) : f.residueDegree x = 1 := by
  letI := (f.residueFieldMap x).hom.toAlgebra
  have hSurj : Function.Surjective (f.residueFieldMap x) := by
    intro b
    obtain ⟨a, ha⟩ := X.residue_surjective x b
    obtain ⟨t, ht⟩ := f.stalkMap_surjective x a
    refine ⟨Y.residue (f x) t, ?_⟩
    have h := congrArg (fun k : Y.presheaf.stalk (f x) ⟶ X.residueField x => k t)
      (Scheme.residue_residueFieldMap f x)
    change f.residueFieldMap x (Y.residue (f x) t) = X.residue x (f.stalkMap x t) at h
    exact h.trans ((congrArg (X.residue x) ht).trans ha)
  let e := LinearEquiv.ofBijective (Algebra.linearMap (Y.residueField (f x)) (X.residueField x))
    ⟨(f.residueFieldMap x).hom.injective, hSurj⟩
  exact e.finrank_eq.symm.trans (Module.finrank_self _)

open Classical in
/-- The zero-cycle of a fixed point on the threefold. -/
noncomputable def toricFixedPointCycle (i : MaximalChart) : AlgebraicCycle (toricScheme K) ℤ :=
  Function.locallyFinsuppWithin.single (toricFixedPoint K i) 1

/-- Push the principal zero-cycle of the wall coordinate forward along the closed immersion. -/
noncomputable def wallPrincipalCycle (w : WallIndex) : AlgebraicCycle (toricScheme K) ℤ :=
  AlgebraicCycle.map (wallCurveInclusion K w) (fun _ => ()) (fun _ => ())
    (principalWeilDivisor (Additive.ofMul (wallRationalParameter K w))).val

set_option backward.isDefEq.respectTransparency false in
open Classical in
theorem wallPrincipalCycle_eq (w : WallIndex) :
    wallPrincipalCycle K w =
      toricFixedPointCycle K (wallChart w 0) - toricFixedPointCycle K (wallChart w 1) := by
  let f := wallCurveInclusion K w
  have hinj := f.isClosedEmbedding.injective
  have hDegree (y : wallCurve K w) : f.residueDegree y = 1 := residueDegree_one_closedImmersion f y
  apply Function.locallyFinsuppWithin.ext
  intro z
  rw [wallPrincipalCycle, AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
  change (∑ᶠ y ∈ f ⁻¹' {z},
    (principalWeilDivisor (Additive.ofMul (wallRationalParameter K w))).val y *
      (AlgebraicCycle.mapCoeff f (fun _ => ()) (fun _ => ()) y : ℤ)) = _
  simp only [AlgebraicCycle.mapCoeff, if_true, hDegree, Nat.cast_one, mul_one,
    wallRationalParameter_divisor, toricFixedPointCycle, Function.locallyFinsuppWithin.coe_sub,
    Pi.sub_apply, Function.locallyFinsuppWithin.single_apply, ← wallEndpoint_eq_fixedPoint]
  by_cases hz : z ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hz
    have h : f ⁻¹' {f y} = {y} := by
      ext a
      exact hinj.eq_iff
    rw [h, finsum_mem_singleton]
    change _ = (if f y = f (wallEndpoint K w 0) then 1 else 0) -
      (if f y = f (wallEndpoint K w 1) then 1 else 0)
    simp only [hinj.eq_iff]
  · have he : f ⁻¹' {z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hz ⟨y, hy⟩
    have hn (e : Fin 2) : z ≠ wallCurveInclusion K w (wallEndpoint K w e) :=
      fun he => hz ⟨wallEndpoint K w e, he.symm⟩
    simp [he, hn]

/-- The subgroup generated by the pushed-forward principal cycles of the wall parameters. -/
noncomputable def wallZeroCycleRelations : AddSubgroup (AlgebraicCycle (toricScheme K) ℤ) :=
  AddSubgroup.closure (Set.range (wallPrincipalCycle K))

private theorem wallAdjacentToEarlier (i : MaximalChart) (hi : i ≠ 0) :
    ∃ w : WallIndex, wallChart w 1 = i ∧ wallChart w 0 < i := by
  fin_cases i <;> first | exact (hi rfl).elim | decide

private theorem fixedPointCycle_sub_base_mem (i : MaximalChart) :
    toricFixedPointCycle K i - toricFixedPointCycle K 0 ∈ wallZeroCycleRelations K := by
  refine Fin.strong_induction_on (fun i ih => ?_) i
  by_cases hi : i = 0
  · subst i
    rw [sub_self]
    exact (wallZeroCycleRelations K).zero_mem
  · obtain ⟨w, hw, hEarlier⟩ := wallAdjacentToEarlier i hi
    have hb : wallPrincipalCycle K w ∈ wallZeroCycleRelations K :=
      AddSubgroup.subset_closure ⟨w, rfl⟩
    rw [wallPrincipalCycle_eq K w, hw] at hb
    have hStep := (wallZeroCycleRelations K).neg_mem hb
    rw [neg_sub] at hStep
    have hSum := (wallZeroCycleRelations K).add_mem hStep (ih _ hEarlier)
    convert hSum using 1
    abel

/-- The fixed-point zero-cycles agree modulo principal relations on invariant wall curves. -/
theorem fixedPointCycle_sub_mem_wallZeroCycleRelations (i j : MaximalChart) :
    toricFixedPointCycle K i - toricFixedPointCycle K j ∈ wallZeroCycleRelations K := by
  have h := (wallZeroCycleRelations K).sub_mem
    (fixedPointCycle_sub_base_mem K i) (fixedPointCycle_sub_base_mem K j)
  convert h using 1
  abel

end Uniruledness.AppendixA

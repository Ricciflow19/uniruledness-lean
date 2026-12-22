import Uniruledness.AbelianCover.ToricDivisorPullbackFrames
import Uniruledness.AbelianCover.ToricRaySurfacePrincipalCycle

/-!
# Actual Cartier divisors of monomial sections on integral ray surfaces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Classical Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (S : ToricIntegralClosedSurface K) (a : Fin 6)
    (hS : Set.range S.inclusion = rayBoundarySet K a)
    (d : InvariantDivisor) (w : Character)
    (hw : ∀ b : Fin 6, 0 ≤ d b + rayPairing b w)

local instance rayMonomialSurfaceIntegral : IsIntegral S.toScheme := S.integral
local instance rayMonomialSurfaceNoetherian : IsNoetherian S.toScheme := S.noetherian
local instance rayMonomialSurfaceClosed : IsClosedImmersion S.inclusion := S.closedImmersion
local instance rayMonomialChartImmersion (j : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K j) := maximalChartInclusion_isOpenImmersion K j

/-- The effective invariant divisor of the monomial Laurent section. -/
def toricMonomialDivisor (d : InvariantDivisor) (w : Character) : InvariantDivisor :=
  fun b => d b + rayPairing b w

variable (ha : toricMonomialDivisor d w a = 0)
    (s : Γ(cocycleGluedModule K (divisorUnitCocycle K d),⊤))
    (hChart : ∀ j : MaximalChart,
      maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s j =
        AddMonoidAlgebra.single (toricMonomialChartCharacter d w hw j) (1 : K))

set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
include hS ha hChart in
/-- A monomial section having weight zero on the chosen ray remains
nonzero after restriction to its actual surface. -/
theorem toricRayMonomialSection_ne_zero :
    schemeGlobalSectionPullback S.inclusion (cocycleGluedModule K (divisorUnitCocycle K d)) s ≠ 0 := by
  obtain ⟨j,k,l,q,hk,hl,hComp,hL,hq⟩ :=
    exists_toricRaySurfaceAffineChart_through_point K S a hS (genericPoint S.toScheme)
  letI : IsOpenImmersion l := hl
  let U := toricMaximalChartOpen K j
  have hNonempty : Nonempty (S.inclusion ⁻¹ᵁ U) := by
    refine ⟨⟨l q,?_⟩⟩
    change l q ∈ S.inclusion ⁻¹' Set.range (maximalChartInclusion K j)
    rw [← hL]
    exact ⟨q,rfl⟩
  let i : ToricNonemptyPullbackChart K S.inclusion := ⟨j,hNonempty⟩
  have hTop : ⊤ ≤ l ⁻¹ᵁ toricNonemptyPullbackOpen K S.inclusion i := by
    intro z hz
    change l z ∈ S.inclusion ⁻¹' Set.range (maximalChartInclusion K j)
    rw [← hL]
    exact ⟨z,rfl⟩
  let r := CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom
  apply toricDivisorPullbackSection_ne_zero K S.inclusion d s l i r hComp hTop
  change r (maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s j) ≠ 0
  rw [hChart]
  apply rayChartPlaneRingMap_monomial_nonzero
  rw [toricMonomialChartCharacter_weight d w hw j (chartFacet j k)
    (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),hk]
  exact ha

variable (hs : schemeGlobalSectionPullback S.inclusion (cocycleGluedModule K (divisorUnitCocycle K d)) s ≠ 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
include hS ha hChart in
/-- At every codimension-one point of an actual ray surface the
Cartier coefficient is the sum of the weights of the boundaries
containing that point. -/
theorem toricRayMonomialCartier_order (x : S.toScheme) (hx : coheight x = 1) :
    (toricDivisorPullbackCartier K S.inclusion d s hs).toCycle x =
      ∑ b : Fin 6, if S.inclusion x ∈ rayBoundarySet K b then toricMonomialDivisor d w b else 0 := by
  obtain ⟨j,k,l,q,hk,hl,hComp,hL,hq⟩ := exists_toricRaySurfaceAffineChart_through_point K S a hS x
  letI : IsOpenImmersion l := hl
  let U := toricMaximalChartOpen K j
  have hNonempty : Nonempty (S.inclusion ⁻¹ᵁ U) := by
    refine ⟨⟨l q,?_⟩⟩
    change l q ∈ S.inclusion ⁻¹' Set.range (maximalChartInclusion K j)
    rw [← hL]
    exact ⟨q,rfl⟩
  let i : ToricNonemptyPullbackChart K S.inclusion := ⟨j,hNonempty⟩
  have hTop : ⊤ ≤ l ⁻¹ᵁ toricNonemptyPullbackOpen K S.inclusion i := by
    intro z hz
    change l z ∈ S.inclusion ⁻¹' Set.range (maximalChartInclusion K j)
    rw [← hL]
    exact ⟨z,rfl⟩
  have hX : x ∈ toricNonemptyPullbackOpen K S.inclusion i := hq ▸ hTop (show q ∈ (⊤ : (Spec (CommRingCat.of (MvPolynomial (Fin 2) K))).Opens) from trivial)
  let r := CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom
  let m := toricMonomialChartCharacter d w hw j
  have hm : rayPairing (chartFacet j k) m = 0 := by
    rw [toricMonomialChartCharacter_weight d w hw j (chartFacet j k)
      (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩),hk]
    exact ha
  have hq1 : coheight q = 1 := (coheight_eq_of_isOpenImmersion l).symm.trans (hq.symm ▸ hx)
  rw [RationalCartierEquations.toCycle_apply _ (i := i) hX,
    toricDivisorPullbackCartier_equation_affine K S.inclusion d s l i r hComp hTop hs]
  change Scheme.ord (affineChartFunctionFieldMap l
    (r (maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s j))) x = _
  rw [hChart j,← hq]
  change Scheme.ord (affineChartFunctionFieldMap l
    (rayChartPlaneRingMap K j k (AddMonoidAlgebra.single m (1 : K)))) (l q) = _
  rw [raySurfaceChart_monomial_order K l j k m hm q hq1]
  have hMem (t : Fin 3) : rayChartPlaneRingMap K j k
      (rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t)) ∈ q.asIdeal ↔
      S.inclusion (l q) ∈ rayBoundarySet K (chartFacet j t) := by
    have he := congrArg (fun f : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ toricScheme K => f q) hComp
    change S.inclusion (l q) = maximalChartInclusion K j (Spec.map r q) at he
    rw [he,maximalChartInclusion_mem_rayBoundarySet_iff]
    change _ ↔ {rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t)} ⊆
      ((Ideal.comap (rayChartPlaneRingMap K j k).toRingHom q.asIdeal) : Set (ChartRing K (chartFacets j)))
    rw [Set.singleton_subset_iff]
    rfl
  simp_rw [hMem]
  have hSum (t : Fin 3) :
      (if t = k then 0 else if S.inclusion (l q) ∈ rayBoundarySet K (chartFacet j t) then
        rayPairing (chartFacet j t) m else 0) =
        if S.inclusion (l q) ∈ rayBoundarySet K (chartFacet j t) then toricMonomialDivisor d w (chartFacet j t) else 0 := by
    have hWeight : rayPairing (chartFacet j t) m = toricMonomialDivisor d w (chartFacet j t) :=
      toricMonomialChartCharacter_weight d w hw j _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩)
    by_cases ht : t = k
    · subst t
      simp [hk,ha]
    · simp [ht,hWeight]
  simp_rw [hSum]
  let f (b : Fin 6) := if S.inclusion (l q) ∈ rayBoundarySet K b then toricMonomialDivisor d w b else 0
  change (∑ t : Fin 3, f (chartFacet j t)) = ∑ b : Fin 6, f b
  rw [← Finset.sum_image (fun x _ y _ he => chartFacet_injective j he)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro b hb hn
  have hPoint := congrArg (fun F : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ toricScheme K => F q) hComp
  change S.inclusion (l q) = maximalChartInclusion K j (Spec.map r q) at hPoint
  have hOut : S.inclusion (l q) ∉ rayBoundarySet K b := by
    rw [hPoint,maximalChartInclusion_mem_rayBoundarySet_iff,
      chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl hn]
    exact Set.notMem_empty _
  exact if_neg hOut

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ToricRayMonomialCartier
import Uniruledness.AbelianCover.ToricSurfaceWeilChowMap

/-!
# The geometric wall-cycle expansion of a monomial cut on a ray surface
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
    (ha : toricMonomialDivisor d w a = 0)

local instance rayCutIntegral : IsIntegral S.toScheme := S.integral
local instance rayCutNoetherian : IsNoetherian S.toScheme := S.noetherian
local instance rayCutClosed : IsClosedImmersion S.inclusion := S.closedImmersion

variable (s : Γ(cocycleGluedModule K (divisorUnitCocycle K d),⊤))
    (hChart : ∀ j : MaximalChart,
      maximalChartSectionCoordinate K (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)) s j =
        AddMonoidAlgebra.single (toricMonomialChartCharacter d w hw j) (1 : K))
    (hs : schemeGlobalSectionPullback S.inclusion (cocycleGluedModule K (divisorUnitCocycle K d)) s ≠ 0)

/-- The genuine one-cycle cut on the integral ray surface by the
actual monomial section, pushed forward to the threefold. -/
def toricRayMonomialCutCycle : toricGeometricCurveCycles K :=
  toricSurfaceWeilCycleMap K S (toricDivisorPullbackCartier K S.inclusion d s hs).toWeilDivisor

/-- The integer coefficient of a wall in the cut of its ray surface. -/
def toricRayMonomialWallCoefficient (a : Fin 6) (e : InvariantDivisor) (v : WallIndex) : ℤ :=
  if a ∈ wallRays v then ∑ b ∈ wallRays v, e b else 0

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
include hS ha hChart in
/-- Every nonzero component of the actual monomial cut on the ray
surface is a genuine invariant wall curve. -/
theorem toricRayMonomialCutCycle_support (y : toricScheme K)
    (hy : (toricRayMonomialCutCycle K S d s hs).val y ≠ 0) :
    ∃ v : WallIndex, y = (toricIntegralWallCurve K v).genericImage K ∧ a ∈ wallRays v := by
  let D := (toricDivisorPullbackCartier K S.inclusion d s hs).toWeilDivisor
  have hRange : y ∈ Set.range S.inclusion := by
    by_contra hn
    exact hy (closedImmersion_cycle_map_apply_outside S.inclusion D.val y hn)
  obtain ⟨x,rfl⟩ := hRange
  have hCoeff : (toricRayMonomialCutCycle K S d s hs).val (S.inclusion x) = D.val x :=
    closedImmersion_cycle_map_apply_image S.inclusion (residueDegree_one_closedImmersion S.inclusion) D.val x
  have hD := D.property
  rw [AlgebraicCycle.mem_weilDivisors] at hD
  have hx : coheight x = 1 := hD (fun h0 => hy (hCoeff.trans h0))
  have hsum : (∑ b : Fin 6, if S.inclusion x ∈ rayBoundarySet K b then toricMonomialDivisor d w b else 0) ≠ 0 := by
    intro h0
    exact hy (hCoeff.trans ((toricRayMonomialCartier_order K S a hS d w hw ha s hChart hs x hx).trans h0))
  have hOther : ∃ b : Fin 6, b ≠ a ∧ S.inclusion x ∈ rayBoundarySet K b := by
    by_contra! hn
    apply hsum
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = a
    · subst b
      simp [ha]
    · simp [hn b hb]
  obtain ⟨b,hb,hbMem⟩ := hOther
  let C := S.pointCurve K x hx
  have hC : C.genericImage K = S.inclusion x := S.pointCurve_genericImage K x hx
  have haMem : S.inclusion x ∈ rayBoundarySet K a := hS ▸ Set.mem_range_self x
  obtain ⟨v,hv⟩ := toricIntegralCurve_genericImage_eq_wall_of_two_boundaries K C a b hb.symm
    (hC.symm ▸ haMem) (hC.symm ▸ hbMem)
  refine ⟨v,hC.symm.trans hv,?_⟩
  exact (toricWallGenericImage_mem_boundary_iff K v a).mp ((hC.symm.trans hv) ▸ haMem)

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
include hS ha hChart in
/-- The coefficient at an actual wall generic point equals the fan
coefficient computed from the two ray weights. -/
theorem toricRayMonomialCutCycle_apply_wall (v : WallIndex) :
    (toricRayMonomialCutCycle K S d s hs).val ((toricIntegralWallCurve K v).genericImage K) =
      toricRayMonomialWallCoefficient a (toricMonomialDivisor d w) v := by
  let C := toricIntegralWallCurve K v
  let y := C.genericImage K
  let D := (toricDivisorPullbackCartier K S.inclusion d s hs).toWeilDivisor
  by_cases hv : a ∈ wallRays v
  · have hY : y ∈ Set.range S.inclusion := hS.symm ▸ (toricWallGenericImage_mem_boundary_iff K v a).mpr hv
    obtain ⟨x,hx⟩ := hY
    obtain ⟨j,k,l,q,hk,hl,hComp,hL,hq⟩ := exists_toricRaySurfaceAffineChart_through_point K S a hS x
    letI : IsOpenImmersion l := hl
    have hGround : l ≫ (S.inclusion ≫ toricStructureMap K) =
        Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin 2) K))) := by
      rw [← Category.assoc,hComp,Category.assoc,maximalChartInclusion_comp_structureMap,faceStructureMap]
      exact specMap_algHom_comp_ground K (rayChartPlaneRingMap K j k)
    letI : q.asIdeal.IsPrime := q.isPrime
    have hTr := toricCurvePoint_surfaceChart_quotient_trdeg_one K S l hGround q C
      ((congrArg S.inclusion hq).trans hx)
    have hDim : Algebra.trdeg K (MvPolynomial (Fin 2) K) = (2 : Cardinal.{u}) := by
      rw [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin]
      norm_num
    have hq1 : coheight q = 1 := (idealHeight_eq_coheight _ q).symm.trans
      (finiteTypeDomain_prime_height_one_of_trdeg_two_one K _ hDim q.asIdeal hTr)
    have hx1 : coheight x = 1 := (congrArg coheight hq).symm.trans
      ((coheight_eq_of_isOpenImmersion l).trans hq1)
    have hCoeff : (toricRayMonomialCutCycle K S d s hs).val y = D.val x :=
      (congrArg (toricRayMonomialCutCycle K S d s hs).val hx).symm.trans
        (closedImmersion_cycle_map_apply_image S.inclusion (residueDegree_one_closedImmersion S.inclusion) D.val x)
    change (toricRayMonomialCutCycle K S d s hs).val y = _
    rw [hCoeff]
    change (toricDivisorPullbackCartier K S.inclusion d s hs).toCycle x = _
    rw [toricRayMonomialCartier_order K S a hS d w hw ha s hChart hs x hx1,hx]
    change (∑ b : Fin 6, if (toricIntegralWallCurve K v).genericImage K ∈ rayBoundarySet K b then toricMonomialDivisor d w b else 0) = _
    simp_rw [toricWallGenericImage_mem_boundary_iff K v]
    rw [toricRayMonomialWallCoefficient,if_pos hv,← Finset.sum_filter]
    congr 1
    ext b
    simp
  · have hY : y ∉ Set.range S.inclusion := by
      rw [hS]
      exact fun h => hv ((toricWallGenericImage_mem_boundary_iff K v a).mp h)
    rw [toricRayMonomialWallCoefficient,if_neg hv]
    exact closedImmersion_cycle_map_apply_outside S.inclusion D.val y hY

set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
include hS ha hChart in
/-- A monomial cut is the sum of the genuine invariant wall cycles
with their actual multiplicities. -/
theorem toricRayMonomialCutCycle_eq_wallSum :
    toricRayMonomialCutCycle K S d s hs =
      ∑ v : WallIndex, toricRayMonomialWallCoefficient a (toricMonomialDivisor d w) v •
        toricIntegralCurveCycle K (toricIntegralWallCurve K v) := by
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  change (toricRayMonomialCutCycle K S d s hs).val y =
    ((toricGeometricCurveCycles K).subtype (∑ v : WallIndex,
      toricRayMonomialWallCoefficient a (toricMonomialDivisor d w) v •
        toricIntegralCurveCycle K (toricIntegralWallCurve K v))) y
  simp only [map_sum,map_zsmul,AddSubgroup.subtype_apply,Function.locallyFinsuppWithin.coe_sum,
    Finset.sum_apply,Function.locallyFinsuppWithin.coe_zsmul,zsmul_eq_mul]
  by_cases hy : ∃ v : WallIndex, y = (toricIntegralWallCurve K v).genericImage K
  · obtain ⟨v,rfl⟩ := hy
    rw [toricRayMonomialCutCycle_apply_wall K S a hS d w hw ha s hChart hs v]
    rw [Finset.sum_eq_single v]
    · simp [toricIntegralCurveCycle,Function.locallyFinsuppWithin.single_apply]
    · intro u hu hne
      have hneq : (toricIntegralWallCurve K v).genericImage K ≠ (toricIntegralWallCurve K u).genericImage K :=
        fun he => hne ((toricWallGenericImage_injective K he).symm)
      simp [toricIntegralCurveCycle,Function.locallyFinsuppWithin.single_apply,hneq]
    · simp
  · have h0 : (toricRayMonomialCutCycle K S d s hs).val y = 0 := by
      by_contra h
      obtain ⟨v,hv,_⟩ := toricRayMonomialCutCycle_support K S a hS d w hw ha s hChart hs y h
      exact hy ⟨v,hv⟩
    rw [h0]
    symm
    apply Finset.sum_eq_zero
    intro v _
    have hneq : y ≠ (toricIntegralWallCurve K v).genericImage K := fun h => hy ⟨v,h⟩
    simp [toricIntegralCurveCycle,Function.locallyFinsuppWithin.single_apply,hneq]

end

end Uniruledness.AbelianCover

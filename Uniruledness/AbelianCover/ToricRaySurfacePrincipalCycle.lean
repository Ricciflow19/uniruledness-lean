import Uniruledness.AbelianCover.ToricRaySurfaceCharacterOrders
import Uniruledness.AbelianCover.ToricCurveOnSurfaceChart

/-!
# Principal cycles from characters on the actual ray surfaces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA Classical
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The coefficient assigned to a wall by a zero-ray-weight
character on the given ray surface. -/
def rayWallCharacterCoefficient (a : Fin 6) (m : Character) (w : WallIndex) : ℤ :=
  if a ∈ wallRays w then ∑ b ∈ wallRays w, rayPairing b m else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each point on the ray surface has a polynomial ray chart
associated to a maximal ambient chart containing the point. -/
theorem exists_toricRaySurfaceAffineChart_through_point
    (S : ToricIntegralClosedSurface K) (a : Fin 6)
    (hS : Set.range S.inclusion = rayBoundarySet K a) (x : S.toScheme) :
    ∃ (j : MaximalChart) (k : Fin 3)
      (l : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ S.toScheme)
      (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) K))),
      chartFacet j k = a ∧ IsOpenImmersion l ∧
      l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫
        maximalChartInclusion K j ∧
      Set.range l = S.inclusion ⁻¹' Set.range (maximalChartInclusion K j) ∧ l q = x := by
  have hx : S.inclusion x ∈ rayBoundarySet K a := hS ▸ Set.mem_range_self x
  obtain ⟨j,p,hp⟩ := maximalCharts_jointlySurjective K (S.inclusion x)
  have hj : a ∈ chartFacets j := by
    by_contra h
    have hZero := (maximalChartInclusion_mem_rayBoundarySet_iff K a j p).mp (hp.symm ▸ hx)
    rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl h] at hZero
    exact hZero
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hj
  obtain ⟨l,hl,hComp,hRange⟩ := exists_toricRaySurfaceAffineChart_of_range K S j k (hk.symm ▸ hS)
  have hX : x ∈ Set.range l := by
    rw [hRange]
    exact ⟨p,hp⟩
  obtain ⟨q,hq⟩ := hX
  exact ⟨j,k,l,q,hk,hl,hComp,hRange,hq⟩

variable (S : ToricIntegralClosedSurface K) (a : Fin 6)
    (hS : Set.range S.inclusion = rayBoundarySet K a)
    (J : Ideal (ChartRing K {a}))
    (l₀ : Spec (CommRingCat.of (ChartRing K {a} ⧸ J)) ⟶ S.toScheme)
    [Nonempty (Spec (CommRingCat.of (ChartRing K {a} ⧸ J)))] [IsOpenImmersion l₀]
    (h₀ : l₀ ≫ S.inclusion = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
      toricFaceInclusion K (rayFanFace a))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
include hS h₀ in
/-- Every nonzero coefficient of the pushed principal character
cycle is at a genuine wall generic point lying on the given ray. -/
theorem raySurfaceCharacterPrincipalCycle_support
    (m : characterMonoid ({a} : Finset (Fin 6))) (hm : rayPairing a m = 0)
    (y : toricScheme K)
    (hy : toricSurfacePrincipalCycle K S (raySurfaceCharacterFunction K S a J l₀ m) y ≠ 0) :
    ∃ w : WallIndex, y = (toricIntegralWallCurve K w).genericImage K ∧ a ∈ wallRays w := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  let v := raySurfaceCharacterFunction K S a J l₀ m
  have hRange : y ∈ Set.range S.inclusion := by
    by_contra hn
    exact hy (closedImmersion_cycle_map_apply_outside S.inclusion (rationalFunctionCycle v) y hn)
  obtain ⟨x,rfl⟩ := hRange
  have hCoeff : toricSurfacePrincipalCycle K S v (S.inclusion x) = Scheme.ord v x :=
    closedImmersion_cycle_map_apply_image S.inclusion (residueDegree_one_closedImmersion S.inclusion)
      (rationalFunctionCycle v) x
  have hx : coheight x = 1 := by
    by_contra hn
    exact hy (hCoeff.trans (Scheme.ord_eq_zero_of_coheight_neq_one hn v))
  obtain ⟨j,k,l,q,hk,hl,hComp,hL,hq⟩ := exists_toricRaySurfaceAffineChart_through_point K S a hS x
  letI : IsOpenImmersion l := hl
  have hq1 : coheight q = 1 := (coheight_eq_of_isOpenImmersion l).symm.trans (hq.symm ▸ hx)
  have hOrd := raySurfaceCharacterFunction_order_chart K S a J l₀ h₀ j k hk l hComp hL m hm q hq1
  have hsum : (∑ t : Fin 3, if t = k then 0 else
      if S.inclusion x ∈ rayBoundarySet K (chartFacet j t) then
        rayPairing (chartFacet j t) m else 0) ≠ 0 := by
    rw [hq] at hOrd
    exact fun he => hy (hCoeff.trans (hOrd.trans he))
  have hOther : ∃ b : Fin 6, b ≠ a ∧ S.inclusion x ∈ rayBoundarySet K b := by
    by_contra! h
    apply hsum
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t = k
    · simp [ht]
    · have hne : chartFacet j t ≠ a := fun he => ht (chartFacet_injective j (he.trans hk.symm))
      simp [ht,h _ hne]
  obtain ⟨b,hb,hbMem⟩ := hOther
  let C := S.pointCurve K x hx
  have hC : C.genericImage K = S.inclusion x := S.pointCurve_genericImage K x hx
  have haMem : S.inclusion x ∈ rayBoundarySet K a := hS ▸ Set.mem_range_self x
  obtain ⟨w,hw⟩ := toricIntegralCurve_genericImage_eq_wall_of_two_boundaries K C a b hb.symm
    (hC.symm ▸ haMem) (hC.symm ▸ hbMem)
  refine ⟨w,hC.symm.trans hw,?_⟩
  exact (toricWallGenericImage_mem_boundary_iff K w a).mp ((hC.symm.trans hw) ▸ haMem)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
include hS h₀ in
/-- The coefficient of a principal character cycle at an actual
wall generic point is exactly the corresponding fan character coefficient. -/
theorem raySurfaceCharacterPrincipalCycle_apply_wall
    (m : characterMonoid ({a} : Finset (Fin 6))) (hm : rayPairing a m = 0)
    (w : WallIndex) :
    toricSurfacePrincipalCycle K S (raySurfaceCharacterFunction K S a J l₀ m)
      ((toricIntegralWallCurve K w).genericImage K) = rayWallCharacterCoefficient a m w := by
  letI := S.integral
  letI := S.noetherian
  letI := S.closedImmersion
  let C := toricIntegralWallCurve K w
  let y := C.genericImage K
  let v := raySurfaceCharacterFunction K S a J l₀ m
  by_cases ha : a ∈ wallRays w
  · have hY : y ∈ Set.range S.inclusion :=
      hS.symm ▸ (toricWallGenericImage_mem_boundary_iff K w a).mpr ha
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
    have hCoeff : toricSurfacePrincipalCycle K S v y = Scheme.ord v (l q) :=
      ((congrArg (toricSurfacePrincipalCycle K S v) ((congrArg S.inclusion hq).trans hx)).symm).trans
        (closedImmersion_cycle_map_apply_image S.inclusion (residueDegree_one_closedImmersion S.inclusion)
          (rationalFunctionCycle v) (l q))
    change toricSurfacePrincipalCycle K S v y = _
    rw [hCoeff,raySurfaceCharacterFunction_order_chart K S a J l₀ h₀ j k hk l hComp hL m hm q hq1]
    simp_rw [hq,hx]
    change (∑ t : Fin 3, if t = k then 0 else
      if (toricIntegralWallCurve K w).genericImage K ∈ rayBoundarySet K (chartFacet j t) then
        rayPairing (chartFacet j t) m else 0) = _
    simp_rw [toricWallGenericImage_mem_boundary_iff K w]
    rw [rayWallCharacterCoefficient,if_pos ha]
    have hWall : wallRays w ⊆ chartFacets j := by
      intro b hb
      have hMem := (toricWallGenericImage_mem_boundary_iff K w b).mpr hb
      have hPoint : y = maximalChartInclusion K j
          (Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) q) :=
        ((congrArg S.inclusion hq).trans hx).symm.trans (congrArg
          (fun f : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ toricScheme K => f q) hComp)
      change y ∈ rayBoundarySet K b at hMem
      rw [hPoint,maximalChartInclusion_mem_rayBoundarySet_iff] at hMem
      by_contra hn
      rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl hn] at hMem
      exact hMem
    have hSum (t : Fin 3) :
        (if t = k then 0 else if chartFacet j t ∈ wallRays w then rayPairing (chartFacet j t) m else 0) =
          if chartFacet j t ∈ wallRays w then rayPairing (chartFacet j t) m else 0 := by
      by_cases ht : t = k
      · subst t
        simp [hk,ha,hm]
      · simp [ht]
    simp_rw [hSum]
    let T := Finset.univ.filter (fun t : Fin 3 => chartFacet j t ∈ wallRays w)
    have hImage : T.image (chartFacet j) = wallRays w := by
      ext b
      constructor
      · intro hb
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp ht).2
      · intro hb
        obtain ⟨t,ht,htb⟩ := Finset.mem_image.mp (hWall hb)
        exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨ht,htb.symm ▸ hb⟩,htb⟩
    rw [← Finset.sum_filter]
    change ∑ t ∈ T, rayPairing (chartFacet j t) m = _
    rw [← hImage,Finset.sum_image (fun _ _ _ _ he => chartFacet_injective j he)]
  · have hY : y ∉ Set.range S.inclusion := by
      rw [hS]
      exact fun h => ha ((toricWallGenericImage_mem_boundary_iff K w a).mp h)
    rw [rayWallCharacterCoefficient,if_neg ha]
    exact closedImmersion_cycle_map_apply_outside S.inclusion (rationalFunctionCycle v) y hY

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ToricRaySurfaceCharacterFunction

/-!
# Orders of Laurent characters on the actual ray surfaces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA Classical
open scoped BigOperators

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

/-- The generic image of a genuine invariant wall curve belongs
to each of its adjacent maximal affine charts. -/
theorem toricWallGenericImage_mem_adjacentChart (w : WallIndex) (e : Fin 2) :
    (toricIntegralWallCurve K w).genericImage K ∈ Set.range (maximalChartInclusion K (wallChart w e)) := by
  let l := wallAffineChart K w e
  letI : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
  letI : IsOpenImmersion l := wallAffineChart_isOpenImmersion K w e
  letI : IsDominant l := ⟨l.isOpenEmbedding.isOpen_range.dense
    ⟨l (genericPoint (Spec (CommRingCat.of (Polynomial K)))),Set.mem_range_self _⟩⟩
  let q := genericPoint (Spec (CommRingCat.of (Polynomial K)))
  refine ⟨Spec.map (CommRingCat.ofHom (wallChartEvaluation K w e).toRingHom) q,?_⟩
  have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶ toricScheme K => f q)
    (wallAffineChart_comp K w e)
  change wallCurveInclusion K w (l q) = _ at h
  rw [dominant_genericPoint_eq l] at h
  exact h.symm

/-- The generic image of a wall curve belongs to exactly the two
ray boundaries defining that wall. -/
theorem toricWallGenericImage_mem_boundary_iff (w : WallIndex) (b : Fin 6) :
    (toricIntegralWallCurve K w).genericImage K ∈ rayBoundarySet K b ↔ b ∈ wallRays w := by
  constructor
  · intro h
    have hMem (e : Fin 2) : b ∈ chartFacets (wallChart w e) := by
      obtain ⟨p,hp⟩ := toricWallGenericImage_mem_adjacentChart K w e
      have hZero := (maximalChartInclusion_mem_rayBoundarySet_iff K b (wallChart w e) p).mp (hp.symm ▸ h)
      by_contra hn
      rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl hn] at hZero
      exact hZero
    rw [← wallCharts_inter]
    exact Finset.mem_inter.mpr ⟨hMem 0,hMem 1⟩
  · intro hb
    letI : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
    have h : (toricIntegralWallCurve K w).genericImage K ∈ Set.range (wallCurveInclusion K w) :=
      ⟨genericPoint (wallCurve K w),rfl⟩
    rw [wallCurveInclusion_range] at h
    exact h b hb

/-- Different invariant wall curves have different generic images. -/
theorem toricWallGenericImage_injective :
    Function.Injective (fun w : WallIndex => (toricIntegralWallCurve K w).genericImage K) := by
  intro w v h
  change (toricIntegralWallCurve K w).genericImage K = (toricIntegralWallCurve K v).genericImage K at h
  have he : wallRays w = wallRays v := by
    ext b
    rw [← toricWallGenericImage_mem_boundary_iff K w b,h,toricWallGenericImage_mem_boundary_iff K v b]
  exact (show Function.Injective wallRays from by decide) he

variable (S : ToricIntegralClosedSurface K) (a : Fin 6)
    (J : Ideal (ChartRing K {a}))
    (l₀ : Spec (CommRingCat.of (ChartRing K {a} ⧸ J)) ⟶ S.toScheme)
    [Nonempty (Spec (CommRingCat.of (ChartRing K {a} ⧸ J)))] [IsOpenImmersion l₀]
    (h₀ : l₀ ≫ S.inclusion = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫
      toricFaceInclusion K (rayFanFace a))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
include h₀ in
/-- At a codimension-one point of a polynomial ray chart the
order of a Laurent character is the sum of its weights on the other
actual ray boundaries containing its ambient image. -/
theorem raySurfaceCharacterFunction_order_chart
    (j : MaximalChart) (k : Fin 3) (ha : chartFacet j k = a)
    (l : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ S.toScheme)
    [IsOpenImmersion l]
    (hl : l ≫ S.inclusion = Spec.map (CommRingCat.ofHom (rayChartPlaneRingMap K j k).toRingHom) ≫
      maximalChartInclusion K j)
    (hRange : Set.range l = S.inclusion ⁻¹' Set.range (maximalChartInclusion K j))
    (m : characterMonoid ({a} : Finset (Fin 6))) (hm : rayPairing a m = 0)
    (q : Spec (CommRingCat.of (MvPolynomial (Fin 2) K))) (hq : coheight q = 1) :
    letI := S.integral; letI := S.noetherian
    Scheme.ord (raySurfaceCharacterFunction K S a J l₀ m) (l q) =
      ∑ t : Fin 3, if t = k then 0 else
        if S.inclusion (l q) ∈ rayBoundarySet K (chartFacet j t) then
          rayPairing (chartFacet j t) m else 0 := by
  letI := S.integral
  letI := S.noetherian
  let r := rayChartPlaneRingMap K j k
  let f := (affineChartFunctionFieldMap l).hom
  obtain ⟨u,v,hM,hu,hv,hEq⟩ :=
    raySurfaceCharacterFunction_chart_ratio K S a J l₀ h₀ j k ha l hl hRange m hm
  have hNonzero (z : characterMonoid (chartFacets j)) (hz : rayPairing a z = 0) :
      f (r (AddMonoidAlgebra.single z (1 : K))) ≠ 0 := by
    have h := rayChartPlaneRingMap_monomial_nonzero K j k z (ha.symm ▸ hz)
    exact fun h0 => h (affineChartFunctionFieldMap_injective l (h0.trans f.map_zero.symm))
  rw [hEq,Scheme.ord_div _ (hNonzero u hu) (hNonzero v hv),
    raySurfaceChart_monomial_order K l j k u (ha.symm ▸ hu) q hq,
    raySurfaceChart_monomial_order K l j k v (ha.symm ▸ hv) q hq,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : t = k
  · simp [ht]
  · simp only [if_neg ht]
    have hMem : r (rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t)) ∈ q.asIdeal ↔
        S.inclusion (l q) ∈ rayBoundarySet K (chartFacet j t) := by
      have he := congrArg (fun f : Spec (CommRingCat.of (MvPolynomial (Fin 2) K)) ⟶ toricScheme K =>
        f q) hl
      change S.inclusion (l q) = maximalChartInclusion K j
        (Spec.map (CommRingCat.ofHom r.toRingHom) q) at he
      rw [he,maximalChartInclusion_mem_rayBoundarySet_iff]
      change _ ↔ {rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) (chartFacet j t)} ⊆
        ((Ideal.comap r.toRingHom q.asIdeal) : Set (ChartRing K (chartFacets j)))
      rw [Set.singleton_subset_iff]
      rfl
    rw [hMem]
    by_cases h : S.inclusion (l q) ∈ rayBoundarySet K (chartFacet j t)
    · rw [if_pos h,if_pos h,if_pos h,← map_sub,hM]
    · simp [h]

end

end Uniruledness.AbelianCover

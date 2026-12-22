import Uniruledness.AbelianCover.ComplexProjectiveLineCharts
import Uniruledness.AbelianCover.NormalizationCoordinateWallGluing
import Uniruledness.AbelianCover.ToricWallDeRhamPeriod
import Uniruledness.AbelianCover.HolomorphicAtlasChartMap

/-!
# Holomorphic compact projective-line maps for the invariant walls
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev P := ComplexProjectiveLine
private abbrev c := complexProjectiveLineChart
private abbrev C := toricComplexVertexChart
private abbrev L := toricWallAffineParametrization

/-- The two affine parametrizations of an actual invariant wall give
a map of the ordinary complex projective line into the toric seed. -/
def toricWallProjectiveLineMap (w : WallIndex) (q : P) : toricComplexPoints := by
  classical
  exact if q ∈ (c 0).source then L w 0 (c 0 q) else L w 1 (c 1 q)

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricWallProjectiveLineMap_affine (w : WallIndex) (e : Fin 2) (z : ℂ) :
    toricWallProjectiveLineMap w (complexProjectiveLineMap e z) = L w e z := by
  fin_cases e
  · change toricWallProjectiveLineMap w (complexProjectiveLineMap 0 z) = L w 0 z
    have h : complexProjectiveLineMap 0 z ∈ (c 0).source := by rw [complexProjectiveLineChart_source]; exact mem_range_self z
    rw [toricWallProjectiveLineMap,if_pos h,complexProjectiveLineChart_apply_map]
  · change toricWallProjectiveLineMap w (complexProjectiveLineMap 1 z) = L w 1 z
    by_cases h : complexProjectiveLineMap 1 z ∈ (c 0).source
    · have hz : z ≠ 0 := (complexProjectiveLineMap_mem_other_chart_iff 1 0 (by decide) z).mp h
      rw [toricWallProjectiveLineMap,if_pos h,complexProjectiveLineChart_transition_formula 1 0 (by decide) z hz,
        toricWallAffineParametrization_inv w z⁻¹ (inv_ne_zero hz),inv_inv]
    · rw [toricWallProjectiveLineMap,if_neg h,complexProjectiveLineChart_apply_map]

theorem toricWallProjectiveLineMap_chart (w : WallIndex) (e : Fin 2) (q : P)
    (hq : q ∈ (c e).source) :
    toricWallProjectiveLineMap w q = L w e (c e q) := by
  have h := (c e).left_inv hq
  change complexProjectiveLineMap e (c e q) = q at h
  exact (congrArg (toricWallProjectiveLineMap w) h.symm).trans (toricWallProjectiveLineMap_affine w e (c e q))

theorem toricWallProjectiveLineMap_continuous (w : WallIndex) :
    Continuous (toricWallProjectiveLineMap w) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨e,he⟩ := complexProjectiveLineChart_cover q
  have h : ContinuousAt ((L w e) ∘ c e) q :=
    (L w e).continuous.continuousAt.comp ((c e).continuousAt he)
  apply h.congr_of_eventuallyEq
  filter_upwards [(c e).open_source.eventually_mem he] with r hr
  exact toricWallProjectiveLineMap_chart w e r hr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The map of the projective line is holomorphic for the chosen
ordinary complex charts. -/
theorem toricWallProjectiveLineMap_holomorphic (w : WallIndex) :
    HolomorphicAtlasMap c C (toricWallProjectiveLineMap w) := by
  refine ⟨toricWallProjectiveLineMap_continuous w,?_⟩
  intro e j z hz hj
  let i := wallChart w e
  let A := wallComplexAffineAxis w e
  have hMap (y : ℂ) : toricWallProjectiveLineMap w ((c e).symm y) = toricComplexVertexMap i (A y) :=
    toricWallProjectiveLineMap_affine w e y
  have hSource : A z ∈ ((C i).symm.trans (C j)).source := by
    refine ⟨?_,?_⟩
    · change A z ∈ (C i).target
      rw [toricComplexVertexChart_target_univ]
      trivial
    · change toricComplexVertexMap i (A z) ∈ (C j).source
      rwa [hMap z] at hj
  have hAna : AnalyticAt ℂ (((C i).symm.trans (C j)) : V → V) (A z) :=
    toricComplexVertexChart_transition_analyticAt i j (A z) hSource
  have hEq : (C j ∘ toricWallProjectiveLineMap w ∘ (c e).symm) =
      (((C i).symm.trans (C j)) : V → V) ∘ A := by
    funext y
    exact congrArg (C j) (hMap y)
  rw [hEq]
  exact hAna.comp (A.analyticAt z)

/-- The two normalized complex projective-line coordinates are
holomorphic on their overlap. -/
theorem complexProjectiveLineChart_transition_analyticAt (i j : Fin 2) (z : ℂ)
    (hz : z ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ ((c i).symm.trans (c j)) z := by
  by_cases hij : i = j
  · subst j
    have h : (((c i).symm.trans (c i)) : ℂ → ℂ) = id := by
      funext x
      exact (c i).right_inv (by simp)
    rw [h]
    exact analyticAt_id
  · have hNe : z ≠ 0 := (complexProjectiveLineMap_mem_other_chart_iff i j hij z).mp hz.2
    have hNear : (fun y : ℂ => y⁻¹) =ᶠ[𝓝 z] (((c i).symm.trans (c j)) : ℂ → ℂ) := by
      filter_upwards [((c i).symm.trans (c j)).open_source.eventually_mem hz] with y hy
      have hy₀ : y ≠ 0 := (complexProjectiveLineMap_mem_other_chart_iff i j hij y).mp hy.2
      exact (complexProjectiveLineChart_transition_formula i j hij y hy₀).symm
    exact (analyticAt_id.inv hNe).congr hNear

end
end Uniruledness.AbelianCover

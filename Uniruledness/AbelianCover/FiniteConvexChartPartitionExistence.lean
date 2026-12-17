import Uniruledness.AbelianCover.FiniteBallChartRefinement
import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.FiniteConvexChartPartition

/-!
# Convex chart partitions on compact complex atlases
-/

namespace Uniruledness.AbelianCover

open Set Metric
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {N F J : Type*} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F] [ChartedSpace F N] [IsManifold (𝓘(ℝ, F)) ∞ N]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact holomorphic atlas with smooth real charts has a finite
ball refinement with a smooth subordinate partition. -/
theorem exists_finite_ballTargetChart_partition
    (d : J → OpenPartialHomeomorph N F) (s : N → J) (hs : ∀ q, q ∈ (d (s q)).source)
    (hd : ∀ j k y, y ∈ ((d j).symm.trans (d k)).source → AnalyticAt ℂ ((d j).symm.trans (d k)) y)
    (hAtlas : ∀ j, d j ∈ IsManifold.maximalAtlas (𝓘(ℝ, F)) ∞ N) :
    ∃ (K : Finset N) (r : K → ℝ),
      let e (q : K) := ballTargetChart (d (s q)) (d (s q) q) (r q)
      (∀ p, ∃ q : K, p ∈ (e q).source) ∧
      (∀ j k y, y ∈ ((e j).symm.trans (e k)).source → AnalyticAt ℂ ((e j).symm.trans (e k)) y) ∧
      Nonempty (FiniteConvexChartPartition e) := by
  classical
  obtain ⟨K, r, hr, hT, hCover⟩ := exists_finite_ballTargetChart_cover d s hs
  let e (q : K) := ballTargetChart (d (s q)) (d (s q) q) (r q)
  have hEq (q : K) : (e q).target = ball (d (s q) q) (r q) := ballTargetChart_target (hT q)
  have he (q : K) : e q ∈ IsManifold.maximalAtlas (𝓘(ℝ, F)) ∞ N := by
    change ballTargetChart _ _ _ ∈ _
    rw [ballTargetChart, OpenPartialHomeomorph.trans_of_set' _ isOpen_ball]
    exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓘(ℝ, F))) (hAtlas (s q))
      ((d (s q)).isOpen_inter_preimage isOpen_ball)
  have hCover' : (univ : Set N) ⊆ ⋃ q, (e q).source := fun p _ => mem_iUnion.mpr (hCover p)
  obtain ⟨ρ, hNonneg, hSum, hSupp, hSmooth⟩ := exists_finite_smooth_chart_partition_infty e he hCover'
  refine ⟨K, r, hCover, ?_, ⟨⟨Subtype.val, ?_, ?_, ρ, hNonneg, hSupp, hSum, hSmooth⟩⟩⟩
  · intro j k y hy
    exact ballTargetChart_transition_analyticAt d hd (s j) (s k) _ _ _ _ y (hT j) hy
  · intro j
    change j.val ∈ (e j).source
    rw [show (e j).source = _ from ballTargetChart_source (d (s j)) _ _]
    exact ⟨hs j, mem_ball_self (hr j)⟩
  · intro j
    rw [hEq j]
    exact convex_ball _ _

end

end Uniruledness.AbelianCover

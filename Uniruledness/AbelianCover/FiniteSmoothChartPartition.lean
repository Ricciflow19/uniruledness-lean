import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth finite partitions subordinate to manifold charts
-/

namespace Uniruledness.AbelianCover

open Set
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

variable {M E ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [Fintype ι]

/-- A finite smooth chart cover of a compact manifold admits a
partition of unity whose weights are smooth in every chart. -/
theorem exists_finite_smooth_chart_partition_infty
    (c : ι → OpenPartialHomeomorph M E)
    (hAtlas : ∀ i, c i ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hCover : (univ : Set M) ⊆ ⋃ i, (c i).source) :
    ∃ p : ι → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i, p i y = 1) ∧
      (∀ i, tsupport (p i) ⊆ (c i).source) ∧
      ∀ i j, ContDiffOn ℝ ∞ (fun x => p j ((c i).symm x)) (c i).target := by
  obtain ⟨q, hq⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).open_source) hCover
  let p (i : ι) := (q i : M → ℝ)
  refine ⟨p, q.nonneg, ?_, hq, ?_⟩
  · intro y
    simpa only [finsum_eq_sum_of_fintype, p] using q.sum_eq_one (mem_univ y)
  · intro i j
    have hInv : ContMDiffOn (𝓘(ℝ, E)) (𝓘(ℝ, E)) ∞ (c i).symm (c i).target :=
      contMDiffOn_symm_of_mem_maximalAtlas (hAtlas i)
    exact contMDiffOn_iff_contDiffOn.mp ((q j).contMDiff.comp_contMDiffOn hInv)

/-- A finite smooth chart cover of a compact manifold admits a
partition of unity whose weights are smooth in every chart. -/
theorem exists_finite_smooth_chart_partition
    (c : ι → OpenPartialHomeomorph M E)
    (hAtlas : ∀ i, c i ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) ∞ M)
    (hCover : (univ : Set M) ⊆ ⋃ i, (c i).source) :
    ∃ p : ι → M → ℝ,
      (∀ i y, 0 ≤ p i y) ∧ (∀ y, ∑ i, p i y = 1) ∧
      (∀ i, tsupport (p i) ⊆ (c i).source) ∧
      ∀ i j, ContDiffOn ℝ 1 (fun x => p j ((c i).symm x)) (c i).target := by
  obtain ⟨p, hp, hpOne, hpSupp, hpSmooth⟩ := exists_finite_smooth_chart_partition_infty c hAtlas hCover
  exact ⟨p, hp, hpOne, hpSupp, fun i j => (hpSmooth i j).of_le (by simp)⟩

end

end Uniruledness.AbelianCover

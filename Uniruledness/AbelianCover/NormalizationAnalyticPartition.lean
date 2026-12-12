import Uniruledness.AbelianCover.FiniteSmoothChartPartition
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas

/-!
# Smooth partitions on finite analytic refinements of the normalization
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold Topology

noncomputable section

private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

local instance normalizationPartitionHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any finite analytic chart cover of the normalization admits a smooth
partition of unity subordinate to those charts. -/
theorem normalizationComplexAnalyticChart_exists_smoothPartition {T : Type} [Fintype T]
    (A : T → NormalizationComplexAnalyticChart) (hCover : ∀ q : M, ∃ i, q ∈ (A i).chart.source) :
    ∃ w : T → M → ℝ, (∀ i q, 0 ≤ w i q) ∧ (∀ q, ∑ i, w i q = 1) ∧
      (∀ i, tsupport (w i) ⊆ (A i).chart.source) ∧
      ∀ i j, ContDiffOn ℝ ∞ (fun x => w j ((A i).chart.symm x)) (A i).chart.target := by
  let c (i : T) := (A i).chart
  letI : ChartedSpace V M :=
    { atlas := range c
      chartAt := fun q => c (hCover q).choose
      mem_chart_source := fun q => (hCover q).choose_spec
      chart_mem_atlas := fun q => mem_range_self (hCover q).choose }
  letI : IsManifold (𝓘(ℝ, V)) ∞ M := by
    apply isManifold_of_contDiffOn
    intro e f he hf
    obtain ⟨i, rfl⟩ := he
    obtain ⟨j, rfl⟩ := hf
    intro x hx
    have h : x ∈ (c i).target ∧ (c i).symm x ∈ (c j).source := hx.1
    have hR : AnalyticAt ℝ ((c i).symm.trans (c j)) x :=
      ((A i).transition_analyticAt (A j) x h.1 h.2).restrictScalars
    exact hR.contDiffAt.contDiffWithinAt
  have hAtlas (i : T) : c i ∈ IsManifold.maximalAtlas (𝓘(ℝ, V)) ∞ M :=
    IsManifold.subset_maximalAtlas (mem_range_self i)
  exact exists_finite_smooth_chart_partition_infty c hAtlas (fun q _ => by
    obtain ⟨i, hi⟩ := hCover q
    exact mem_iUnion_of_mem i hi)

end

end Uniruledness.AbelianCover

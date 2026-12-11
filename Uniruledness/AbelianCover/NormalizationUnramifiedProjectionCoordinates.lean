import Uniruledness.AbelianCover.NormalizationExceptionalWallHolomorphic

/-!
# The base-coordinate projection gives coherent unramified coordinates
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- Project to the fixed affine coordinates on one toric vertex chart. -/
def normalizationProjectionInVertex (i : MaximalChart) (q : normalizationComplexPoints) : V :=
  toricComplexVertexChart i (normalizationComplexProjection q)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every unramified point over a fixed vertex, the projection
coordinates agree on the entire source of a compatible analytic chart. -/
theorem normalizationProjectionInVertex_exists_analyticChart (i : MaximalChart)
    (q : normalizationComplexPoints) (hUnramified : normalizationComplexProjection q ∈ toricComplexBranchComplement)
    (z : V) (hProj : normalizationComplexProjection q = toricComplexVertexMap i z) :
    ∃ A : NormalizationComplexAnalyticChart,
      q ∈ A.chart.source ∧ A.baseIndex = i ∧
        ∀ q' ∈ A.chart.source, normalizationProjectionInVertex i q' = A.chart q' := by
  obtain ⟨A, hA, hIndex, _, hAP⟩ :=
    normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex q hUnramified i z hProj
  refine ⟨A, hA, hIndex, fun q' hq' => ?_⟩
  have h := hAP (A.chart q') (A.chart.map_source hq')
  rw [A.chart.left_inv hq'] at h
  rw [normalizationProjectionInVertex, h, toricComplexVertexChart_apply_vertexMap]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed vertex coordinates are holomorphic on the unramified part
of the inverse image of that vertex. -/
theorem normalizationProjectionInVertex_contMDiffOn (i : MaximalChart) :
    letI := normalizationComplexAnalyticChartedSpace
    ContMDiffOn (𝓘(ℂ, V)) (𝓘(ℂ, V)) ω (normalizationProjectionInVertex i)
      (normalizationComplexProjection ⁻¹' (toricComplexBranchComplement ∩ (toricComplexVertexChart i).source)) := by
  letI := normalizationComplexAnalyticChartedSpace
  intro q hq
  have hUnramified : normalizationComplexProjection q ∈ toricComplexBranchComplement := hq.1
  have hBase : normalizationComplexProjection q ∈ (toricComplexVertexChart i).source := hq.2
  rw [toricComplexVertexChart_source] at hBase
  obtain ⟨z, hz⟩ := hBase
  obtain ⟨A, hA, _, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i q hUnramified z hz.symm
  have hId : OpenPartialHomeomorph.refl V ∈ IsManifold.maximalAtlas (𝓘(ℂ, V)) ω V :=
    StructureGroupoid.id_mem_maximalAtlas _
  have hChartCont : ContinuousAt A.chart q :=
    A.chart.continuousOn.continuousAt (A.chart.open_source.mem_nhds hA)
  have hCoordNear : (fun q' => A.chart q') =ᶠ[𝓝 q] normalizationProjectionInVertex i := by
    filter_upwards [A.chart.open_source.eventually_mem hA] with q' hq'
    exact (hCoord q' hq').symm
  have hAt : ContMDiffAt (𝓘(ℂ, V)) (𝓘(ℂ, V)) ω (normalizationProjectionInVertex i) q := by
    apply (contMDiffAt_iff_of_mem_maximalAtlas A.mem_maximalAtlas hId hA (mem_univ _)).mpr
    refine ⟨hChartCont.congr hCoordNear, ?_⟩
    have hNear : (fun w : V => w) =ᶠ[𝓝 (A.chart q)]
        (fun w => normalizationProjectionInVertex i (A.chart.symm w)) := by
      filter_upwards [A.chart.open_target.eventually_mem (A.chart.map_source hA)] with w hw
      rw [hCoord _ (A.chart.map_target hw), A.chart.right_inv hw]
    have hIdAt : AnalyticAt ℂ (fun w : V => w) (A.chart q) := analyticAt_id
    exact (hIdAt.congr hNear).contDiffAt.contDiffWithinAt
  exact hAt.contMDiffWithinAt

end

end Uniruledness.AbelianCover

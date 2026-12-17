import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Uniruledness.AbelianCover.NormalizationExceptionalWallComplexLift
import Uniruledness.AbelianCover.NormalizationUnramifiedAnalyticCharts

/-!
# Holomorphicity of the affine exceptional-wall lifts
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

private theorem analyticChart_transition_mem_groupoid (A B : NormalizationComplexAnalyticChart) :
    (A.chart.symm.trans B.chart) ∈ contDiffGroupoid ω (𝓘(ℂ, V)) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  constructor
  · intro z hz
    have h : z ∈ (A.chart.symm.trans B.chart).source := hz.1
    rw [OpenPartialHomeomorph.trans_source] at h
    exact (A.transition_analyticAt B z h.1 h.2).contDiffAt.contDiffWithinAt
  · intro z hz
    have h : z ∈ (A.chart.symm.trans B.chart).target := hz.1
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target] at h
    exact (B.transition_analyticAt A z h.1 h.2).contDiffAt.contDiffWithinAt

/-- Every explicit analytic chart is compatible with the chosen manifold atlas. -/
theorem NormalizationComplexAnalyticChart.mem_maximalAtlas (A : NormalizationComplexAnalyticChart) :
    letI := normalizationComplexAnalyticChartedSpace
    A.chart ∈ IsManifold.maximalAtlas (𝓘(ℂ, V)) ω normalizationComplexPoints := by
  letI := normalizationComplexAnalyticChartedSpace
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  rintro e ⟨q, rfl⟩
  exact ⟨analyticChart_transition_mem_groupoid A (normalizationComplexPoint_has_analyticChart q).choose,
    analyticChart_transition_mem_groupoid (normalizationComplexPoint_has_analyticChart q).choose A⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each affine lift of the exceptional wall is holomorphic in the
actual normalization's complex manifold structure. -/
theorem normalizationExceptionalWallAffineLift_contMDiff (e : Fin 2) :
    letI := normalizationComplexAnalyticChartedSpace
    ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, V)) ω (normalizationExceptionalWallAffineLift e) := by
  letI := normalizationComplexAnalyticChartedSpace
  intro z
  let i := wallChart 0 e
  let L := normalizationExceptionalWallAffineLift e
  let F := wallComplexAffineAxis 0 e
  have hProj (t : ℂ) : normalizationComplexProjection (L t) = toricComplexVertexMap i (F t) :=
    normalizationExceptionalWallAffineLift_projection e t
  obtain ⟨A, hA, _, _, hAP⟩ := normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex
    (L z) (normalizationExceptionalWallAffineLift_unramified e z) i (F z) (hProj z)
  have hId : OpenPartialHomeomorph.refl ℂ ∈ IsManifold.maximalAtlas (𝓘(ℂ, ℂ)) ω ℂ :=
    StructureGroupoid.id_mem_maximalAtlas _
  apply (contMDiffAt_iff_of_mem_maximalAtlas hId A.mem_maximalAtlas (mem_univ z) hA).mpr
  refine ⟨L.continuous.continuousAt, ?_⟩
  have hNear : F =ᶠ[𝓝 z] (fun t => A.chart (L t)) := by
    filter_upwards [L.continuous.continuousAt.eventually (A.chart.open_source.eventually_mem hA)] with t ht
    have h := hAP (A.chart (L t)) (A.chart.map_source ht)
    rw [A.chart.left_inv ht] at h
    exact (toricComplexVertexMap_openEmbedding i).injective ((hProj t).symm.trans h)
  exact ((F.analyticAt z).congr hNear).contDiffAt.contDiffWithinAt

end

end Uniruledness.AbelianCover

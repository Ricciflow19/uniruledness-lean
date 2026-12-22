import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold

/-!
# Holomorphicity of the actual normalization projection
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalization morphism is complex analytic in the ordinary
complex manifold structures on the source and the target. -/
theorem normalizationComplexProjection_contMDiff :
    letI := normalizationComplexAnalyticChartedSpace
    letI := toricComplexAnalyticChartedSpace
    ContMDiff (𝓘(ℂ, V)) (𝓘(ℂ, V)) ω normalizationComplexProjection := by
  letI := normalizationComplexAnalyticChartedSpace
  letI := toricComplexAnalyticChartedSpace
  letI : IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := normalizationComplexPoints_isManifold
  letI : IsManifold (𝓘(ℂ, V)) ω toricComplexPoints := toricComplexPoints_isManifold
  intro q
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  have hA : q ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  let i := A.baseIndex
  let B := toricComplexVertexChart i
  let z := A.chart q
  have hz : z ∈ A.chart.target := A.chart.map_source hA
  have hBase : A.baseChart = toricComplexVertexMap i := by
    funext w
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    exact Subtype.ext ((A.baseChart_schemePoint w).symm.trans (toricComplexVertexMap_schemePoint i w))
  have hProj (w : V) (hw : w ∈ A.chart.target) :
      normalizationComplexProjection (A.chart.symm w) = toricComplexVertexMap i (A.decode w).1 := by
    rw [← hBase, A.base_coordinate w hw]
  have hB : normalizationComplexProjection q ∈ B.source := by
    have h := hProj z hz
    change normalizationComplexProjection (A.chart.symm (A.chart q)) = _ at h
    rw [A.chart.left_inv hA] at h
    rw [toricComplexVertexChart_source i]
    exact ⟨(A.decode z).1, h.symm⟩
  have hMaxA : A.chart ∈ IsManifold.maximalAtlas (𝓘(ℂ, V)) ω normalizationComplexPoints :=
    (contDiffGroupoid ω (𝓘(ℂ, V))).subset_maximalAtlas (mem_range_self q)
  have hMaxB : B ∈ IsManifold.maximalAtlas (𝓘(ℂ, V)) ω toricComplexPoints :=
    (contDiffGroupoid ω (𝓘(ℂ, V))).subset_maximalAtlas (mem_range_self i)
  apply (contMDiffAt_iff_of_mem_maximalAtlas hMaxA hMaxB hA hB).mpr
  refine ⟨normalizationComplexProjection_continuous.continuousAt, ?_⟩
  let L : (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V V
  have hAna : AnalyticAt ℂ (fun w => (A.decode w).1) z :=
    (L.analyticAt (A.decode z)).comp (A.decode_analytic z hz)
  have hNear : (fun w => (A.decode w).1) =ᶠ[𝓝 z]
      (fun w => B (normalizationComplexProjection (A.chart.symm w))) := by
    filter_upwards [A.chart.open_target.eventually_mem hz] with w hw
    change (A.decode w).1 = toricComplexVertexChart i (normalizationComplexProjection (A.chart.symm w))
    rw [hProj w hw, toricComplexVertexChart_apply_vertexMap]
  exact (hAna.congr hNear).contDiffAt.contDiffWithinAt

end

end Uniruledness.AbelianCover

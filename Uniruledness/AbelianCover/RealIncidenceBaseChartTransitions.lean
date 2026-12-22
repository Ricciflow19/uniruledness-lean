import Uniruledness.AbelianCover.ToricFixedRealManifold
import Uniruledness.AbelianCover.RealProjectiveCubicMap
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth changes of the two real affine atlases used in the incidence family. -/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev J (d : Fin 4) := {j : Fin 4 // j ≠ d}

/-- Real toric vertex transitions are smooth, also across shared toric divisors. -/
theorem toricRealVertexChart_transition_contDiffAt (i j : MaximalChart) (z : U)
    (hz : toricRealVertexMap i z ∈ (toricRealVertexChart j).source) :
    ContDiffAt ℝ ∞ (fun w => toricRealVertexChart j (toricRealVertexMap i w)) z := by
  have h : realToricCoordinateInclusion z ∈ ((toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)).source := by
    refine ⟨?_, hz⟩
    change realToricCoordinateInclusion z ∈ ((toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph (toricComplexVertexMap i)).source
    rw [(toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph_source]
    exact mem_univ _
  have hAna := toricComplexVertexChart_transition_analyticAt i j (realToricCoordinateInclusion z) h
  have hSmooth := (hAna.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
  change ContDiffAt ℝ ∞ (fun w => realToricCoordinateProjection
    (toricComplexVertexChart j ((toricComplexVertexChart i).symm (realToricCoordinateInclusion w)))) z
  exact realToricCoordinateProjection.contDiff.contDiffAt.comp z (hSmooth.comp z realToricCoordinateInclusion.contDiff.contDiffAt)

/-- A point of the normalized real chart with pivot `i` belongs to the chart
with pivot `j` exactly when its `j`th homogeneous coordinate is nonzero. -/
theorem realProjectiveCoordinateMap_mem_other_chart_iff (i j : Fin 4) (z : J i → ℝ) :
    realProjectiveCoordinateMap i z ∈ (realProjectiveCoordinateChart j).source ↔ realProjectiveChartVector i z j ≠ 0 := by
  change (realProjectiveCoordinateMap i z).val ∈
    ((complexProjectiveCoordinateMap_isOpenEmbedding j).toOpenPartialHomeomorph (complexProjectiveCoordinateMap j)).target ↔ _
  rw [(complexProjectiveCoordinateMap_isOpenEmbedding j).toOpenPartialHomeomorph_target,
    realProjectiveCoordinateMap_coe, complexProjectiveCoordinateMap_mem_range_iff]
  have h : complexProjectiveChartVector i (fun k => (z k : ℂ)) j = (realProjectiveChartVector i z j : ℂ) := by
    by_cases hj : j = i <;> simp [complexProjectiveChartVector, realProjectiveChartVector, hj]
  rw [h]
  exact Complex.ofReal_ne_zero

/-- The overlapping real affine projective coordinates are the ordinary ratios of the homogeneous vector. -/
theorem realProjectiveCoordinateChart_transition_formula (i j : Fin 4) (z : J i → ℝ)
    (hz : realProjectiveCoordinateMap i z ∈ (realProjectiveCoordinateChart j).source) :
    realProjectiveCoordinateChart j (realProjectiveCoordinateMap i z) =
      fun k => realProjectiveChartVector i z k.val / realProjectiveChartVector i z j := by
  have hNZ := (realProjectiveCoordinateMap_mem_other_chart_iff i j z).mp hz
  have h := realProjectivePoint_normalize (realProjectiveChartVector i z) (realProjectiveChartVector_ne_zero i z) j hNZ
  change realProjectiveCoordinateMap i z = realProjectiveCoordinateMap j
    (fun k => realProjectiveChartVector i z k.val / realProjectiveChartVector i z j) at h
  rw [h]
  exact (realProjectiveCoordinateChart j).right_inv (by simp)

private theorem chartVectorCoordinate_contDiff (i k : Fin 4) :
    ContDiff ℝ ∞ (fun z : J i → ℝ => realProjectiveChartVector i z k) := by
  by_cases hk : k = i
  · simpa [realProjectiveChartVector, hk] using (contDiff_const : ContDiff ℝ ∞ (fun _ : J i → ℝ => (1 : ℝ)))
  · simp only [realProjectiveChartVector, dite_eq_right hk]
    exact (ContinuousLinearMap.proj (⟨k, hk⟩ : J i) : (J i → ℝ) →L[ℝ] ℝ).contDiff

/-- Real projective chart transitions are smooth on every overlapping affine pivot domain. -/
theorem realProjectiveCoordinateChart_transition_contDiffAt (i j : Fin 4) (z : J i → ℝ)
    (hz : realProjectiveCoordinateMap i z ∈ (realProjectiveCoordinateChart j).source) :
    ContDiffAt ℝ ∞ (fun v => realProjectiveCoordinateChart j (realProjectiveCoordinateMap i v)) z := by
  have hNZ := (realProjectiveCoordinateMap_mem_other_chart_iff i j z).mp hz
  have h : ContDiffAt ℝ ∞ (fun v : J i → ℝ => fun k : J j => realProjectiveChartVector i v k.val / realProjectiveChartVector i v j) z := by
    apply contDiffAt_pi.mpr
    intro k
    exact (chartVectorCoordinate_contDiff i k.val).contDiffAt.div (chartVectorCoordinate_contDiff i j).contDiffAt hNZ
  have hNear : (fun v => realProjectiveCoordinateChart j (realProjectiveCoordinateMap i v)) =ᶠ[𝓝 z]
      (fun v => fun k : J j => realProjectiveChartVector i v k.val / realProjectiveChartVector i v j) := by
    have hMap : Continuous (realProjectiveCoordinateMap i) := continuousOn_univ.mp (by
      have h' := (realProjectiveCoordinateChart i).symm.continuousOn
      change ContinuousOn (realProjectiveCoordinateMap i) (realProjectiveCoordinateChart i).target at h'
      rw [realProjectiveCoordinateChart_target] at h'
      exact h')
    filter_upwards [hMap.continuousAt.eventually ((realProjectiveCoordinateChart j).open_source.eventually_mem hz)] with v hv
    exact realProjectiveCoordinateChart_transition_formula i j v hv
  exact h.congr_of_eventuallyEq hNear

end

end Uniruledness.AbelianCover

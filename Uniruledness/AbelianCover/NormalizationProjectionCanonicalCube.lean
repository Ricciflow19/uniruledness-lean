import Uniruledness.AbelianCover.CanonicalCubeProjectionDensity
import Uniruledness.AbelianCover.NormalizationStokes
import Uniruledness.AbelianCover.NormalizationUnramifiedProjectionCoordinates

/-!
# Canonical cube densities in the fixed toric projections of the normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance normalizationProjectionCube_charted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In each atlas chart containing an unramified point, the fixed vertex
projection is holomorphic with a nonvanishing Jacobian determinant. -/
theorem normalizationProjectionInVertex_chart_analyticAt_det_ne_zero
    (i : MaximalChart) (a x : Z) (hx : x ∈ (chartAt V a).source)
    (hu : normalizationComplexProjection x ∈ toricComplexBranchComplement)
    (v : V) (hv : normalizationComplexProjection x = toricComplexVertexMap i v) :
    let C := chartAt V a
    let F := normalizationProjectionInVertex i ∘ C.symm
    AnalyticAt ℂ F (C x) ∧ (complexChartTransitionMatrix F (C x)).det ≠ 0 := by
  let C := (normalizationComplexPoint_has_analyticChart a).choose
  change x ∈ C.chart.source at hx
  obtain ⟨A, hA, _, hCoord⟩ := normalizationProjectionInVertex_exists_analyticChart i x hu v hv
  let T := C.chart.symm.trans A.chart
  have hTgt : C.chart x ∈ C.chart.target := C.chart.map_source hx
  have hInv : C.chart.symm (C.chart x) = x := C.chart.left_inv hx
  have hDomain : C.chart.symm (C.chart x) ∈ A.chart.source := by rwa [hInv]
  have hTs : C.chart x ∈ T.source := by
    change C.chart x ∈ C.chart.target ∧ C.chart.symm (C.chart x) ∈ A.chart.source
    exact ⟨hTgt, hDomain⟩
  have hT : AnalyticAt ℂ T (C.chart x) := C.transition_analyticAt A _ hTgt hDomain
  have hTiAt : T (C.chart x) = A.chart x := congrArg A.chart hInv
  have hTi : AnalyticAt ℂ T.symm (T (C.chart x)) := by
    rw [hTiAt]
    apply A.transition_analyticAt C _ (A.chart.map_source hA)
    rwa [A.chart.left_inv hA]
  let F := normalizationProjectionInVertex i ∘ C.chart.symm
  have hNear : T =ᶠ[𝓝 (C.chart x)] F := by
    filter_upwards [T.open_source.eventually_mem hTs] with w hw
    exact (hCoord (C.chart.symm w) hw.2).symm
  change AnalyticAt ℂ F (C.chart x) ∧ (complexChartTransitionMatrix F (C.chart x)).det ≠ 0
  refine ⟨hT.congr hNear, ?_⟩
  have hDet := complexChartTransitionMatrix_det_ne_zero T _ hTs hT.differentiableAt hTi.differentiableAt
  rw [complexChartTransitionMatrix_det_eq_fderiv_det, ← hNear.fderiv_eq (𝕜 := ℂ),
    ← complexChartTransitionMatrix_det_eq_fderiv_det]
  exact hDet

/-- A reference density given on the atlas, expressed at a point in a
fixed unramified vertex projection coframe. -/
def normalizationProjectionCanonicalCubeDensity (q : Z → V → ℝ) (i : MaximalChart) (x : Z) : ℝ :=
  canonicalCubeProjectionDensity (chartAt V x) (q x) (normalizationProjectionInVertex i) x

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection coframe density can be calculated in any atlas
chart containing the point. -/
theorem normalizationProjectionCanonicalCubeDensity_eq_chart
    (q : Z → V → ℝ)
    (hFrame : ∀ a b : Z, ∀ x ∈ (chartAt V a).source, x ∈ (chartAt V b).source →
      q a (chartAt V a x) = q b (chartAt V b x) * Complex.normSq
        (((complexChartTransitionMatrix ((chartAt V a).symm.trans (chartAt V b)) (chartAt V a x)).det⁻¹) ^ 3))
    (i : MaximalChart) (a x : Z) (hx : x ∈ (chartAt V a).source)
    (hF : DifferentiableAt ℂ (normalizationProjectionInVertex i ∘ (chartAt V a).symm) (chartAt V a x)) :
    normalizationProjectionCanonicalCubeDensity q i x =
      canonicalCubeProjectionDensity (chartAt V a) (q a) (normalizationProjectionInVertex i) x := by
  let c := chartAt V x
  let d := chartAt V a
  let T := c.symm.trans d
  have hc : x ∈ c.source := mem_chart_source V x
  have hSource : c x ∈ T.source := by
    change c x ∈ c.target ∧ c.symm (c x) ∈ d.source
    rw [c.left_inv hc]
    exact ⟨c.map_source hc, hx⟩
  have hT := normalizationComplexPoints_chartTransition_analyticAt x a (c x) hSource
  have hTi := normalizationComplexPoints_chartTransition_analyticAt a x (T (c x)) (T.map_source hSource)
  have hDet := complexChartTransitionMatrix_det_ne_zero T _ hSource hT.differentiableAt hTi.differentiableAt
  exact canonicalCubeProjectionDensity_eq_of_transition c d (q x) (q a)
    (normalizationProjectionInVertex i) hc hx hT.differentiableAt hDet hF (hFrame x a x hc hx)

end

end Uniruledness.AbelianCover

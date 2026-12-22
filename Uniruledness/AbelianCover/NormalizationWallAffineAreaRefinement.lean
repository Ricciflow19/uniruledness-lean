import Uniruledness.AbelianCover.NormalizationWallAffineArea
import Uniruledness.AbelianCover.NormalizationDeRhamAtlasRefinement

/-!
# Computing a wall area density in a chart of an analytic refinement
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance affineWallAreaRefinementCharted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling a two-form back along a wall parameter gives the same density
when the form is evaluated in a chart of an analytic refinement. -/
theorem normalizationWallAreaDensity_eq_refinedChart {I : Type*}
    (A : I → NormalizationComplexAnalyticChart) (hCover : ∀ q : Z, ∃ i, q ∈ (A i).chart.source)
    (η : closedChartTwoForms (fun i => (A i).chart) (holomorphicAtlasDerivative (fun i => (A i).chart)))
    (L : Fin 2 → C(ℂ, Z))
    (hL : ∀ e i z, L e z ∈ (c i).source → AnalyticAt ℂ (c i ∘ L e) z)
    (e : Fin 2) (j : I) (z : ℂ) (hj : L e z ∈ (A j).chart.source) :
    normalizationWallAreaDensity L (normalizationClosedTwoForm_toOrdinary A hCover η).val e z =
      (η.val j ((A j).chart (L e z))).compContinuousLinearMap
        (fderiv ℝ ((A j).chart ∘ L e) z) ![1, Complex.I] := by
  let q := L e z
  let B := (normalizationComplexPoint_has_analyticChart q).choose
  let T := (c q).symm.trans (A j).chart
  have hq : L e z ∈ (c q).source := mem_chart_source V q
  have hx : c q q ∈ T.source := by
    refine ⟨(c q).map_source hq, ?_⟩
    change (c q).symm (c q q) ∈ (A j).chart.source
    rwa [(c q).left_inv hq]
  have ht : AnalyticAt ℂ T (c q q) :=
    B.transition_analyticAt (A j) (c q q) hx.1 hx.2
  have hD : fderiv ℝ ((A j).chart ∘ L e) z =
      ((fderiv ℂ T (c q q)).restrictScalars ℝ).comp (fderiv ℝ (c q ∘ L e) z) :=
    holomorphicCurve_fderiv_chart_transition (c q) (A j).chart (L := L e)
      (L e).continuous.continuousAt hq (hL e q z hq) ht
  have hη := normalizationClosedTwoForm_toOrdinary_apply A hCover η q j (c q q) hx
  change (normalizationClosedTwoForm_toOrdinary A hCover η).val q (c q q) =
    (η.val j (T (c q q))).compContinuousLinearMap (fderiv ℝ (T : V → V) (c q q)) at hη
  have hAt : T (c q q) = (A j).chart q := congrArg (A j).chart ((c q).left_inv hq)
  rw [hAt, ht.differentiableAt.fderiv_restrictScalars ℝ] at hη
  unfold normalizationWallAreaDensity
  change ((normalizationClosedTwoForm_toOrdinary A hCover η).val q (c q q)).compContinuousLinearMap
    (fderiv ℝ (c q ∘ L e) z) ![1, Complex.I] = _
  rw [hη, hD]
  rfl

/-- A holomorphic wall parameter remains holomorphic in a chart of any analytic refinement. -/
theorem normalizationWallAffineParameter_analyticAt_refinedChart
    (A : NormalizationComplexAnalyticChart) (L : C(ℂ, Z)) (z : ℂ)
    (hL : ∀ i z, L z ∈ (c i).source → AnalyticAt ℂ (c i ∘ L) z)
    (hz : L z ∈ A.chart.source) : AnalyticAt ℂ (A.chart ∘ L) z := by
  let a := L z
  let B := (normalizationComplexPoint_has_analyticChart a).choose
  have ha : L z ∈ (c a).source := mem_chart_source V a
  let T := (c a).symm.trans A.chart
  have ht : c a a ∈ T.source := by
    refine ⟨(c a).map_source ha, ?_⟩
    change (c a).symm (c a a) ∈ A.chart.source
    rwa [(c a).left_inv ha]
  have hNear : (T : V → V) ∘ (c a ∘ L) =ᶠ[𝓝 z] A.chart ∘ L := by
    filter_upwards [L.continuous.continuousAt.eventually ((c a).open_source.eventually_mem ha)] with w hw
    change A.chart ((c a).symm (c a (L w))) = A.chart (L w)
    rw [(c a).left_inv hw]
  let U : ℂ → V := c a ∘ L
  have hT : AnalyticAt ℂ (T : V → V) (U z) := B.transition_analyticAt A (c a a) ht.1 ht.2
  have hU : AnalyticAt ℂ U z := hL a z ha
  have hComp : AnalyticAt ℂ ((T : V → V) ∘ U) z := hT.comp hU
  exact hComp.congr hNear

end

end Uniruledness.AbelianCover

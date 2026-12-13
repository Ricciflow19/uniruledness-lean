import Uniruledness.AbelianCover.NormalizationCotangentChartEvaluation

/-!
# Testing equality on a dense set in any compatible normalization charts
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Filter Set TopologicalSpace
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev A₀ (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose
private abbrev c (p : Z) := (A₀ p).chart

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationAnalyticCotangentChartEvaluation_chartChange
    (U : Opens Z) (A B : NormalizationComplexAnalyticChart) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart U)
    (hB : A.chart.symm x ∈ B.chart.source) (ω : holomorphicCotangentSections c U) :
    let T := A.chart.symm.trans B.chart
    let hT : T x ∈ holomorphicCotangentExtraChartDomain B.chart U := by
      refine ⟨B.chart.map_source hB, ?_⟩
      change B.chart.symm (B.chart (A.chart.symm x)) ∈ U
      rw [B.chart.left_inv hB]
      exact hx.2
    normalizationAnalyticCotangentChartEvaluation A U x hx ω =
      (normalizationAnalyticCotangentChartEvaluation B U (T x) hT ω).comp (fderiv ℂ T x) := by
  let T := A.chart.symm.trans B.chart
  let q := A.chart.symm x
  let p := B.chart.symm (T x)
  have hp : p = q := B.chart.left_inv hB
  let S := A.chart.symm.trans (c q)
  let R := B.chart.symm.trans (c q)
  have hq : q ∈ (c q).source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hEval (C : NormalizationComplexAnalyticChart) (y : V)
      (hy : y ∈ holomorphicCotangentExtraChartDomain C.chart U) (he : C.chart.symm y = q) :
      normalizationAnalyticCotangentChartEvaluation C U y hy ω =
        (holomorphicCotangentCoordinates c U ω q ((C.chart.symm.trans (c q)) y)).comp
          (fderiv ℂ (C.chart.symm.trans (c q)) y) := by
    rw [normalizationAnalyticCotangentChartEvaluation_apply]
    change (holomorphicCotangentCoordinates c U ω (C.chart.symm y)
      ((C.chart.symm.trans (c (C.chart.symm y))) y)).comp
      (fderiv ℂ (C.chart.symm.trans (c (C.chart.symm y))) y) = _
    rw [he]
  have hT : T x ∈ holomorphicCotangentExtraChartDomain B.chart U := by
    refine ⟨B.chart.map_source hB, ?_⟩
    change p ∈ U
    rw [hp]
    exact hx.2
  change normalizationAnalyticCotangentChartEvaluation A U x hx ω =
    (normalizationAnalyticCotangentChartEvaluation B U (T x) hT ω).comp (fderiv ℂ T x)
  rw [hEval A x hx rfl, hEval B (T x) hT hp]
  have hNear : R ∘ T =ᶠ[𝓝 x] S := by
    filter_upwards [T.open_source.eventually_mem ⟨hx.1, hB⟩] with y hy
    exact congrArg (c q) (B.chart.left_inv hy.2)
  have hS : S x = R (T x) := hNear.eq_of_nhds.symm
  have hR : AnalyticAt ℂ R (T x) := B.transition_analyticAt (A₀ q) (T x) hT.1 (hp.symm ▸ hq)
  have hD : AnalyticAt ℂ T x := A.transition_analyticAt B x hx.1 hB
  have hF : fderiv ℂ S x = (fderiv ℂ R (T x)).comp (fderiv ℂ T x) :=
    hNear.fderiv_eq.symm.trans (fderiv_comp x hR.differentiableAt hD.differentiableAt)
  change (holomorphicCotangentCoordinates c U ω q (S x)).comp (fderiv ℂ S x) =
    ((holomorphicCotangentCoordinates c U ω q (R (T x))).comp (fderiv ℂ R (T x))).comp (fderiv ℂ T x)
  rw [hS, hF, ContinuousLinearMap.comp_assoc]

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationAnalyticCotangentChartEvaluation_chosen (U : Opens Z) (i : Z) (x : V)
    (hx : x ∈ cotangentChartDomain c U i) (ω : holomorphicCotangentSections c U) :
    normalizationAnalyticCotangentChartEvaluation (A₀ i) U x hx ω =
      holomorphicCotangentCoordinates c U ω i x := by
  rw [normalizationAnalyticCotangentChartEvaluation_apply]
  have h := holomorphicCotangentExtraChartCoordinates_eq (c i) id
    (fun a b y hy => (A₀ a).transition_analyticAt (A₀ b) y hy.1 hy.2)
    (fun a y hy => (A₀ i).transition_analyticAt (A₀ a) y hy.1 hy.2)
    (fun q => (normalizationComplexPoint_has_analyticChart q).choose_spec) ω i x hx ((c i).map_target hx.1)
  rw [show normalizationAnalyticCotangentChartCoordinates (A₀ i) U ω x =
    holomorphicCotangentExtraChartCoordinates (c i) id U ω x from rfl, h]
  let T := (c i).symm.trans (c i)
  have hNear : T =ᶠ[𝓝 x] id := by
    filter_upwards [(c i).open_target.eventually_mem hx.1] with y hy
    exact (c i).right_inv hy
  change (holomorphicCotangentCoordinates c U ω i (T x)).comp (fderiv ℂ T x) = _
  rw [hNear.eq_of_nhds, hNear.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id]
  rfl

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationAnalyticCotangentSection_eq_of_dense_charts
    (U : Opens Z) (D : Set Z) (hD : Dense D) (ω η : holomorphicCotangentSections c U)
    (h : ∀ q ∈ (U : Set Z) ∩ D, ∃ (A : NormalizationComplexAnalyticChart)
      (hx : A.chart q ∈ holomorphicCotangentExtraChartDomain A.chart U),
      q ∈ A.chart.source ∧
      normalizationAnalyticCotangentChartEvaluation A U (A.chart q) hx ω =
        normalizationAnalyticCotangentChartEvaluation A U (A.chart q) hx η) :
    ω = η := by
  apply normalizationAnalyticCotangentSection_eq_of_dense U D hD ω η
  intro i x hx hxD
  let q := (c i).symm x
  obtain ⟨A, hA, hSource, he⟩ := h q ⟨hx.2, hxD⟩
  have h₁ := normalizationAnalyticCotangentChartEvaluation_chartChange U (A₀ i) A x hx hSource ω
  have h₂ := normalizationAnalyticCotangentChartEvaluation_chartChange U (A₀ i) A x hx hSource η
  rw [← normalizationAnalyticCotangentChartEvaluation_chosen U i x hx ω,
    ← normalizationAnalyticCotangentChartEvaluation_chosen U i x hx η]
  rw [h₁, h₂]
  exact congrArg (fun p : V →L[ℂ] ℂ => p.comp (fderiv ℂ ((c i).symm.trans A.chart) x)) he

end

end Uniruledness.AbelianCover

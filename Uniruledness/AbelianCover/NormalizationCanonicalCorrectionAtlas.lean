import Uniruledness.AbelianCover.NormalizationBranchCorrectionOverlap
import Uniruledness.AbelianCover.CanonicalCubeReferenceMetric

/-!
# A canonical correction atlas for the normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

/-- A normalization chart with a holomorphic, nonzero correction
factor on an open part of its coordinate domain. -/
structure NormalizationCanonicalCorrectionChart (q : Z) where
  ambient : NormalizationComplexAnalyticChart
  center : q ∈ ambient.chart.source
  domain : Set V
  open_domain : IsOpen domain
  center_in_domain : ambient.chart q ∈ domain
  domain_subset : domain ⊆ ambient.chart.target
  factor : V → ℂ
  factor_analytic : ∀ x ∈ domain, AnalyticAt ℂ factor x
  factor_ne_zero : ∀ x ∈ domain, factor x ≠ 0
  jacobian_factor : ∀ x ∈ domain,
    let P := normalizationChartVertexProjection ambient
    (complexChartTransitionMatrix P x).det ^ 3 =
      factor x * toricBranchEquationProduct ambient.baseIndex (P x) ^ 2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each point belongs to a chart on which the canonical correction
factor is defined throughout the open coordinate domain. -/
def normalizationCanonicalCorrectionChart (q : Z) : NormalizationCanonicalCorrectionChart q := by
  let h := normalizationComplexProjection_has_holomorphic_branchCorrection q
  let C := h.choose
  have hC := h.choose_spec.1
  let P := normalizationChartVertexProjection C
  let z := C.chart q
  let U := h.choose_spec.2.choose
  have hu : AnalyticAt ℂ U (P z) := h.choose_spec.2.choose_spec.1
  have hU₀ : U (P z) ≠ 0 := h.choose_spec.2.choose_spec.2.1
  have hJ := h.choose_spec.2.choose_spec.2.2
  let f := U ∘ P
  have hz : z ∈ C.chart.target := C.chart.map_source hC
  have hF : AnalyticAt ℂ f z := hu.comp (normalizationChartVertexProjection_analyticAt C z hz)
  have hNonzero : ∀ᶠ x in 𝓝 z, f x ≠ 0 :=
    hF.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hU₀)
  have hFactor : ∀ᶠ x in 𝓝 z, (complexChartTransitionMatrix P x).det ^ 3 =
      f x * toricBranchEquationProduct C.baseIndex (P x) ^ 2 := by
    filter_upwards [hJ] with x hx
    rw [toricBranchEquationProduct, ← Finset.prod_pow]
    exact hx
  let W := {x : V | x ∈ C.chart.target ∧ (AnalyticAt ℂ f x ∧ f x ≠ 0) ∧
    (complexChartTransitionMatrix P x).det ^ 3 = f x * toricBranchEquationProduct C.baseIndex (P x) ^ 2}
  have hW : W ∈ 𝓝 z :=
    (C.chart.open_target.eventually_mem hz).and ((hF.eventually_analyticAt.and hNonzero).and hFactor)
  let D := (mem_nhds_iff.mp hW).choose
  obtain ⟨hD, hOpen, hCenter⟩ := (mem_nhds_iff.mp hW).choose_spec
  exact ⟨C, hC, D, hOpen, hCenter, fun _ hx => (hD hx).1, f,
    fun _ hx => (hD hx).2.1.1, fun _ hx => (hD hx).2.1.2, fun _ hx => (hD hx).2.2⟩

/-- Restrict a correction chart to the domain of its nonzero factor. -/
def NormalizationCanonicalCorrectionChart.chart {q : Z} (C : NormalizationCanonicalCorrectionChart q) :
    OpenPartialHomeomorph Z V := (C.ambient.chart.symm.restrOpen C.domain C.open_domain).symm

private theorem NormalizationCanonicalCorrectionChart.mem_source {q : Z}
    (C : NormalizationCanonicalCorrectionChart q) : q ∈ C.chart.source := by
  have hz : C.ambient.chart q ∈ C.chart.target :=
    ⟨C.ambient.chart.map_source C.center, C.center_in_domain⟩
  have h := C.chart.map_target hz
  change C.ambient.chart.symm (C.ambient.chart q) ∈ C.chart.source at h
  rwa [C.ambient.chart.left_inv C.center] at h

/-- Every coordinate in the restricted target lies in the factor's domain. -/
theorem NormalizationCanonicalCorrectionChart.target_subset_domain {q : Z}
    (C : NormalizationCanonicalCorrectionChart q) : C.chart.target ⊆ C.domain :=
  inter_subset_right

/-- The chart restriction remains in the original analytic chart. -/
theorem NormalizationCanonicalCorrectionChart.source_subset_ambient {q : Z}
    (C : NormalizationCanonicalCorrectionChart q) : C.chart.source ⊆ C.ambient.chart.source := by
  intro p hp
  have h : C.ambient.chart p ∈ C.chart.target := C.chart.map_source hp
  have hInv := C.chart.left_inv hp
  change C.ambient.chart.symm (C.ambient.chart p) = p at hInv
  rw [← hInv]
  exact C.ambient.chart.map_target (C.domain_subset (C.target_subset_domain h))

/-- The restricted analytic correction charts cover the whole normalization. -/
def normalizationCanonicalCorrectionChartedSpace : ChartedSpace V Z where
  atlas := range fun q => (normalizationCanonicalCorrectionChart q).chart
  chartAt q := (normalizationCanonicalCorrectionChart q).chart
  mem_chart_source q := (normalizationCanonicalCorrectionChart q).mem_source
  chart_mem_atlas q := mem_range_self q

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transitions of the restricted charts are holomorphic. -/
theorem normalizationCanonicalCorrectionCharts_transition_analyticAt (i j : Z) (x : V)
    (hx : x ∈ ((normalizationCanonicalCorrectionChart i).chart.symm.trans
      (normalizationCanonicalCorrectionChart j).chart).source) :
    AnalyticAt ℂ ((normalizationCanonicalCorrectionChart i).chart.symm.trans
      (normalizationCanonicalCorrectionChart j).chart) x := by
  let C := normalizationCanonicalCorrectionChart i
  let D := normalizationCanonicalCorrectionChart j
  have h : x ∈ C.chart.target ∧ C.ambient.chart.symm x ∈ D.chart.source := hx
  exact C.ambient.transition_analyticAt D.ambient x (C.domain_subset (C.target_subset_domain h.1))
    (D.source_subset_ambient h.2)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The correction atlas is real analytic, so it admits smooth
partition-of-unity constructions. -/
theorem normalizationCanonicalCorrectionAtlas_isRealManifold :
    letI := normalizationCanonicalCorrectionChartedSpace
    IsManifold (𝓘(ℝ, V)) ω Z := by
  letI := normalizationCanonicalCorrectionChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := hf
  intro x hx
  have hA : AnalyticAt ℝ ((normalizationCanonicalCorrectionChart i).chart.symm.trans
      (normalizationCanonicalCorrectionChart j).chart) x :=
    (normalizationCanonicalCorrectionCharts_transition_analyticAt i j x hx.1).restrictScalars
  exact hA.contDiffAt.contDiffWithinAt

end

end Uniruledness.AbelianCover

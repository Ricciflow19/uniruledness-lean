import Uniruledness.AbelianCover.FermatAffineFlatCharts
import Uniruledness.AbelianCover.FermatFlatOverlapTranslations

/-!
# Flat Fermat coordinates throughout a chart
-/

namespace Uniruledness.AbelianCover

open Filter Metric Set
open scoped Topology

noncomputable section

/-- An affine Fermat chart whose coordinate is a primitive of the
Fermat differential at every point of its source. -/
structure FermatAffineTranslationChart where
  chart : OpenPartialHomeomorph affineFermatComplexCurve ℂ
  graph : OpenPartialHomeomorph affineFermatComplexCurve ℂ
  branch : ℂ → ℂ
  primitive : ℂ → ℂ
  chart_apply : ∀ p, chart p = primitive p.val.1
  graph_apply : ∀ p, graph p = p.val.1
  source_subset : chart.source ⊆ graph.source
  local_data : ∀ p ∈ chart.source, ∀ᶠ z in 𝓝 p.val.1,
    (graph.symm z).val = (z, branch z) ∧ AnalyticAt ℂ branch z ∧
      HasDerivAt primitive (branch z - z * deriv branch z) z

/-- A flat chart around an affine graph point can be restricted so that
the same branch and primitive describe the whole chart. -/
theorem affineFermatComplexCurve_has_translationChart (p : affineFermatComplexCurve)
    (hp : p.val.2 ≠ 0) :
    ∃ C : FermatAffineTranslationChart, p ∈ C.chart.source := by
  obtain ⟨e, g, ψ, Φ, hpE, hpG, he, hg, _, hNear⟩ :=
    affineFermatComplexCurve_has_flatChart p hp
  obtain ⟨r, hr, hData⟩ := Metric.mem_nhds_iff.mp hNear
  let S := g.source ∩ (fun q : affineFermatComplexCurve => q.val.1) ⁻¹' ball p.val.1 r
  have hS : IsOpen S := g.open_source.inter (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val))
  let C : FermatAffineTranslationChart :=
    { chart := e.restrOpen S hS
      graph := g
      branch := ψ
      primitive := Φ
      chart_apply := fun q => congrFun he q
      graph_apply := fun q => congrFun hg q
      source_subset := by
        rw [OpenPartialHomeomorph.restrOpen_source]
        exact fun q hq => hq.2.1
      local_data := by
        intro q hq
        rw [OpenPartialHomeomorph.restrOpen_source] at hq
        exact (isOpen_ball.eventually_mem hq.2.2).mono (fun z hz => hData hz) }
  refine ⟨C, ?_⟩
  change p ∈ (e.restrOpen S hS).source
  rw [OpenPartialHomeomorph.restrOpen_source]
  refine ⟨hpE, hpG, ?_⟩
  change p.val.1 ∈ ball p.val.1 r
  exact mem_ball_self hr

theorem FermatAffineTranslationChart.local_equation (C : FermatAffineTranslationChart)
    (p : affineFermatComplexCurve) (hp : p ∈ C.chart.source) :
    ∀ᶠ z in 𝓝 p.val.1, AnalyticAt ℂ C.branch z ∧ z ^ 3 + C.branch z ^ 3 = -1 ∧
      HasDerivAt C.primitive (C.branch z - z * deriv C.branch z) z := by
  filter_upwards [C.local_data p hp] with z hz
  refine ⟨hz.2.1, ?_, hz.2.2⟩
  have h := (C.graph.symm z).property
  change (C.graph.symm z).val.1 ^ 3 + (C.graph.symm z).val.2 ^ 3 = -1 at h
  simpa only [hz.1] using h

theorem FermatAffineTranslationChart.branch_at (C : FermatAffineTranslationChart)
    (p : affineFermatComplexCurve) (hp : p ∈ C.chart.source) :
    C.branch p.val.1 = p.val.2 := by
  have hBase : C.graph.symm p.val.1 = p := by
    rw [← C.graph_apply p, C.graph.left_inv (C.source_subset hp)]
  have h := (C.local_data p hp).self_of_nhds.1
  rw [hBase] at h
  exact (congrArg Prod.snd h).symm

/-- Two primitives in the same affine normalization differ by a
translation near every point in the overlap. -/
theorem FermatAffineTranslationChart.same_affine_transition
    (C D : FermatAffineTranslationChart) (p : affineFermatComplexCurve)
    (hpC : p ∈ C.chart.source) (hpD : p ∈ D.chart.source) :
    ∃ b : ℂ, ∀ᶠ q in 𝓝 p, D.chart q = C.chart q + b := by
  have hpGraph := C.source_subset hpC
  have hTarget : p.val.1 ∈ C.graph.target := C.graph_apply p ▸ C.graph.map_source hpGraph
  have hInv := C.graph.symm.continuousAt hTarget
  have hBase : C.graph.symm p.val.1 = p := by
    rw [← C.graph_apply p, C.graph.left_inv hpGraph]
  have hTo : Tendsto C.graph.symm (𝓝 p.val.1) (𝓝 p) := by
    simpa only [ContinuousAt, hBase] using hInv
  have hBranch : C.branch =ᶠ[𝓝 p.val.1] D.branch := by
    filter_upwards [C.local_data p hpC, D.local_data p hpD,
      hTo.eventually (D.graph.open_source.eventually_mem (D.source_subset hpD))] with z hc hd hz
    have hCoord : D.graph (C.graph.symm z) = z := by
      rw [D.graph_apply, hc.1]
    have hSame : D.graph.symm z = C.graph.symm z :=
      (congrArg (D.graph.symm : ℂ → affineFermatComplexCurve) hCoord).symm.trans (D.graph.left_inv hz)
    exact (congrArg Prod.snd (hc.1.symm.trans ((congrArg Subtype.val hSame).symm.trans hd.1)))
  have hDeriv := eventually_eventually_nhds.mpr hBranch
  obtain ⟨b, hb⟩ := localFlatCoordinates_eq_add_of_eventually_deriv_eq
    (F := D.primitive) (G := C.primitive) (a := p.val.1) (by
      filter_upwards [C.local_data p hpC, D.local_data p hpD, hDeriv] with z hzC hzD hz
      have hEq : C.branch =ᶠ[𝓝 z] D.branch := hz
      refine ⟨hzD.2.2.differentiableAt, hzC.2.2.differentiableAt, ?_⟩
      rw [hzD.2.2.deriv, hzC.2.2.deriv, hEq.self_of_nhds, hEq.deriv_eq])
  refine ⟨b, ?_⟩
  have hProj : ContinuousAt (fun q : affineFermatComplexCurve => q.val.1) p :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  filter_upwards [hProj.eventually hb] with q hq
  simpa only [C.chart_apply, D.chart_apply] using hq

end

end Uniruledness.AbelianCover

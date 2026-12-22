import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Uniruledness.AbelianCover.FermatAffineTranslationChart
import Uniruledness.AbelianCover.FermatCyclicTransitionPoints

/-!
# A translation atlas on the projective Fermat curve
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

private instance : Nonempty affineFermatComplexCurve :=
  ⟨⟨(-1, 0), by
    change (-1 : ℂ) ^ 3 + 0 ^ 3 = -1
    norm_num⟩⟩

private abbrev A := affineFermatComplexCurve
private abbrev E := fermatProjectiveComplexCurve

private def fermatAffineInclusion (i : Fin 3) : OpenPartialHomeomorph A E :=
  (fermatProjectiveCyclicChart_isOpenEmbedding i).toOpenPartialHomeomorph _

private theorem fermatAffineInclusion_apply (i : Fin 3) (p : A) :
    fermatAffineInclusion i p = fermatProjectiveCyclicChart i p := rfl

private theorem fermatAffineInclusion_target (i : Fin 3) :
    (fermatAffineInclusion i).target = range (fermatProjectiveCyclicChart i) :=
  (fermatProjectiveCyclicChart_isOpenEmbedding i).toOpenPartialHomeomorph_target

private theorem fermatAffineInclusion_left_inv (i : Fin 3) (p : A) :
    (fermatAffineInclusion i).symm (fermatProjectiveCyclicChart i p) = p := by
  rw [fermatAffineInclusion,
    (fermatProjectiveCyclicChart_isOpenEmbedding i).toOpenPartialHomeomorph_left_inv]

/-- A flat primitive chart lifted from one cyclic affine normalization. -/
structure FermatProjectiveTranslationChart where
  index : Fin 3
  affine : FermatAffineTranslationChart

def FermatProjectiveTranslationChart.chart (C : FermatProjectiveTranslationChart) :
    OpenPartialHomeomorph E ℂ :=
  (fermatAffineInclusion C.index).symm.trans C.affine.chart

private theorem FermatProjectiveTranslationChart.chart_apply
    (C : FermatProjectiveTranslationChart) (q : E) :
    C.chart q = C.affine.chart ((fermatAffineInclusion C.index).symm q) := rfl

private theorem FermatProjectiveTranslationChart.chart_source
    (C : FermatProjectiveTranslationChart) (q : E) :
    q ∈ C.chart.source ↔ q ∈ (fermatAffineInclusion C.index).target ∧
      (fermatAffineInclusion C.index).symm q ∈ C.affine.chart.source := by
  simp only [chart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage]

theorem fermatProjectiveComplexCurve_has_translationChart (q : E) :
    ∃ C : FermatProjectiveTranslationChart, q ∈ C.chart.source := by
  obtain ⟨i, p, rfl, hp⟩ := fermatProjectiveComplexCurve_has_cyclicGraphPoint q
  obtain ⟨C, hC⟩ := affineFermatComplexCurve_has_translationChart p hp
  let T : FermatProjectiveTranslationChart := ⟨i, C⟩
  refine ⟨T, (T.chart_source _).mpr ⟨?_, ?_⟩⟩
  · change fermatProjectiveCyclicChart i p ∈ (fermatAffineInclusion i).target
    rw [fermatAffineInclusion_target]
    exact mem_range_self p
  · change (fermatAffineInclusion i).symm (fermatProjectiveCyclicChart i p) ∈ C.chart.source
    rwa [fermatAffineInclusion_left_inv]

private theorem fermatAffineInclusion_right_inv {i : Fin 3} {q : E}
    (hq : q ∈ (fermatAffineInclusion i).target) :
    fermatProjectiveCyclicChart i ((fermatAffineInclusion i).symm q) = q :=
  (fermatAffineInclusion i).right_inv hq

private theorem FermatAffineTranslationChart.tendsto_graphInverse
    (C : FermatAffineTranslationChart) (p : A) (hp : p ∈ C.chart.source) :
    Tendsto C.graph.symm (𝓝 p.val.1) (𝓝 p) := by
  have hGraph := C.source_subset hp
  have hTarget : p.val.1 ∈ C.graph.target := C.graph_apply p ▸ C.graph.map_source hGraph
  have hBase : C.graph.symm p.val.1 = p := by
    rw [← C.graph_apply p, C.graph.left_inv hGraph]
  simpa only [ContinuousAt, hBase] using C.graph.symm.continuousAt hTarget

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fermatProjectiveTranslation_first
    (i : Fin 3) (C D : FermatAffineTranslationChart) (q : E)
    (hC : q ∈ (FermatProjectiveTranslationChart.mk i C).chart.source)
    (hD : q ∈ (FermatProjectiveTranslationChart.mk (i + 1) D).chart.source) :
    ∃ b : ℂ, ∀ᶠ w in 𝓝 q,
      (FermatProjectiveTranslationChart.mk (i + 1) D).chart w =
        (FermatProjectiveTranslationChart.mk i C).chart w + b := by
  let U := fermatAffineInclusion i
  let V := fermatAffineInclusion (i + 1)
  let p := U.symm q
  let r := V.symm q
  obtain ⟨hqU, hp⟩ := ((FermatProjectiveTranslationChart.mk i C).chart_source q).mp hC
  obtain ⟨hqV, hr⟩ := ((FermatProjectiveTranslationChart.mk (i + 1) D).chart_source q).mp hD
  have hAt := fermatCyclicTransition_first i
    ((fermatAffineInclusion_right_inv hqU).trans (fermatAffineInclusion_right_inv hqV).symm)
  have hRep : r.val.1 = C.branch p.val.1 / p.val.1 := by
    rw [C.branch_at p hp]
    exact congrArg Prod.fst hAt.2
  have hU : Tendsto U.symm (𝓝 q) (𝓝 p) := U.symm.continuousAt hqU
  have hV : Tendsto V.symm (𝓝 q) (𝓝 r) := V.symm.continuousAt hqV
  have hGraph : (fun z => D.branch (C.branch z / z)) =ᶠ[𝓝 p.val.1] fun z => z⁻¹ := by
    have hIncl : Tendsto (fun z => U (C.graph.symm z)) (𝓝 p.val.1) (𝓝 q) := by
      have hPoint : U p = q := U.right_inv hqU
      have hCont : ContinuousAt (fermatProjectiveCyclicChart i) p :=
        (fermatProjectiveCyclicChart_isOpenEmbedding i).continuous.continuousAt
      have hT : Tendsto U (𝓝 p) (𝓝 q) := by
        rw [← hPoint]
        exact hCont
      exact hT.comp (C.tendsto_graphInverse p hp)
    filter_upwards [C.local_data p hp,
      hIncl.eventually (V.open_target.eventually_mem hqV),
      (hV.comp hIncl).eventually (D.chart.open_source.eventually_mem hr)] with z hz hzV hzD
    let x := C.graph.symm z
    let y := V.symm (U x)
    have hEq : fermatProjectiveCyclicChart i x = fermatProjectiveCyclicChart (i + 1) y :=
      (fermatAffineInclusion_right_inv hzV).symm
    have hChange := (fermatCyclicTransition_first i hEq).2
    have hX : x.val = (z, C.branch z) := hz.1
    rw [hX] at hChange
    have hB := D.branch_at y hzD
    rw [hChange] at hB
    exact hB
  have hDdata := (D.local_data r hr).mono (fun _ h => h.2)
  rw [hRep] at hDdata
  obtain ⟨b, hb⟩ := fermatFlatPrimitive_change_first_eq_add hAt.1 (C.local_equation p hp) hDdata hGraph
  refine ⟨b, ?_⟩
  have hProj : Tendsto (fun w : E => (U.symm w).val.1) (𝓝 q) (𝓝 p.val.1) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto.comp hU
  filter_upwards [hProj.eventually hb, U.open_target.eventually_mem hqU,
    V.open_target.eventually_mem hqV, hU.eventually (C.chart.open_source.eventually_mem hp)] with w hw hwU hwV hwC
  have hChange := (fermatCyclicTransition_first i
    ((fermatAffineInclusion_right_inv hwU).trans (fermatAffineInclusion_right_inv hwV).symm)).2
  change D.chart (V.symm w) = C.chart (U.symm w) + b
  rw [C.chart_apply, D.chart_apply, hChange, ← C.branch_at (U.symm w) hwC]
  exact hw

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any two charts of the Fermat translation atlas differ by a local
translation near each point in their common source. -/
theorem FermatProjectiveTranslationChart.overlap_translation
    (C D : FermatProjectiveTranslationChart) (q : E)
    (hC : q ∈ C.chart.source) (hD : q ∈ D.chart.source) :
    ∃ b : ℂ, ∀ᶠ w in 𝓝 q, D.chart w = C.chart w + b := by
  obtain ⟨i, C⟩ := C
  obtain ⟨j, D⟩ := D
  have hCases : j = i ∨ j = i + 1 ∨ i = j + 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hCases with h | h | h
  · subst j
    let U := fermatAffineInclusion i
    let p := U.symm q
    obtain ⟨hqU, hpC⟩ := ((FermatProjectiveTranslationChart.mk i C).chart_source q).mp hC
    obtain ⟨_, hpD⟩ := ((FermatProjectiveTranslationChart.mk i D).chart_source q).mp hD
    obtain ⟨b, hb⟩ := C.same_affine_transition D p hpC hpD
    exact ⟨b, (U.symm.continuousAt hqU).eventually hb⟩
  · subst j
    exact fermatProjectiveTranslation_first i C D q hC hD
  · subst i
    obtain ⟨b, hb⟩ := fermatProjectiveTranslation_first j D C q hD hC
    refine ⟨-b, hb.mono (fun w hw => ?_)⟩
    rw [hw, add_neg_cancel_right]

/-- In the model plane the transition agrees locally with a translation. -/
theorem FermatProjectiveTranslationChart.overlap_eventuallyEq_translation
    (C D : FermatProjectiveTranslationChart) (q : E)
    (hC : q ∈ C.chart.source) (hD : q ∈ D.chart.source) :
    ∃ b : ℂ, (fun z => D.chart (C.chart.symm z)) =ᶠ[𝓝 (C.chart q)] fun z => z + b := by
  obtain ⟨b, hb⟩ := C.overlap_translation D q hC hD
  have hTarget := C.chart.map_source hC
  have hNear := C.chart.symm.continuousAt hTarget
  have hT : Tendsto C.chart.symm (𝓝 (C.chart q)) (𝓝 q) := by
    simpa only [ContinuousAt, C.chart.left_inv hC] using hNear
  refine ⟨b, ?_⟩
  filter_upwards [hT.eventually hb, C.chart.open_target.eventually_mem hTarget] with z hz hzT
  simpa only [C.chart.right_inv hzT] using hz

/-- The transition in the model plane has derivative the identity
at every point in the overlap. -/
theorem FermatProjectiveTranslationChart.overlap_hasDerivAt
    (C D : FermatProjectiveTranslationChart) (q : E)
    (hC : q ∈ C.chart.source) (hD : q ∈ D.chart.source) :
    HasDerivAt (fun z => D.chart (C.chart.symm z)) 1 (C.chart q) := by
  obtain ⟨b, hb⟩ := C.overlap_eventuallyEq_translation D q hC hD
  exact ((hasDerivAt_id (C.chart q)).add_const b).congr_of_eventuallyEq hb


set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a translation chart, an inverse representative is holomorphic and
has nonvanishing derivative in the first cyclic affine coordinate. -/
theorem FermatProjectiveTranslationChart.inverse_has_analytic_representative
    (C : FermatProjectiveTranslationChart) (z : ℂ) (hz : z ∈ C.chart.target) :
    ∃ v : ℂ → Fin 3 → ℂ, AnalyticAt ℂ v z ∧
      (∀ᶠ w in 𝓝 z, ∃ h : v w ≠ 0, (C.chart.symm w).val = Projectivization.mk ℂ (v w) h) ∧
      (∀ w, v w C.index = 1) ∧ (deriv (fun w => v w (C.index + 1)) z ≠ 0) := by
  let U := fermatAffineInclusion C.index
  let a (w : ℂ) : A := U.symm (C.chart.symm w)
  let r (w : ℂ) : ℂ := (a w).val.1
  let p := a z
  let t := p.val.1
  have hSrc (w : ℂ) (hw : w ∈ C.chart.target) : a w ∈ C.affine.chart.source :=
    (C.chart_source _).mp (C.chart.map_target hw) |>.2
  have hp : p ∈ C.affine.chart.source := hSrc z hz
  have hΦz : C.affine.primitive t = z := by
    change C.affine.primitive (a z).val.1 = z
    rw [← C.affine.chart_apply (a z)]
    exact C.chart.right_inv hz
  have hφAnalytic : AnalyticAt ℂ C.affine.primitive t := by
    obtain ⟨s, hSub, hs, ht⟩ := mem_nhds_iff.mp (C.affine.local_data p hp)
    exact DifferentiableOn.analyticAt
      (fun w hw => ((hSub hw).2.2.differentiableAt).differentiableWithinAt) (hs.mem_nhds ht)
  have hRel : t ^ 2 + C.affine.branch t ^ 2 * deriv C.affine.branch t = 0 := by
    have hEq : (fun w : ℂ => w ^ 3 + C.affine.branch w ^ 3) =ᶠ[𝓝 t] fun _ => -1 :=
      (C.affine.local_equation p hp).mono (fun _ h => h.2.1)
    have hD := ((hasDerivAt_id t).pow 3).add
      (((C.affine.local_data p hp).self_of_nhds.2.1.differentiableAt.hasDerivAt).pow 3)
    have h := hD.unique ((hasDerivAt_const t (-1 : ℂ)).congr_of_eventuallyEq hEq)
    norm_num at h
    linear_combination h / 3
  have hψ : C.affine.branch t ≠ 0 := by
    intro h
    have ht : t = 0 := by
      apply eq_zero_of_pow_eq_zero (n := 2)
      simpa [h] using hRel
    have hEq := (C.affine.local_equation p hp).self_of_nhds.2.1
    change t ^ 3 + C.affine.branch t ^ 3 = -1 at hEq
    rw [h, ht] at hEq
    norm_num at hEq
  have hφD : deriv C.affine.primitive t ≠ 0 := by
    have h := (C.affine.local_data p hp).self_of_nhds.2.2.deriv
    change deriv C.affine.primitive t = C.affine.branch t - t * deriv C.affine.branch t at h
    rw [h]
    have hEq : C.affine.branch t - t * deriv C.affine.branch t = (-1 : ℂ) / C.affine.branch t ^ 2 := by
      apply (eq_div_iff (pow_ne_zero _ hψ)).mpr
      linear_combination (C.affine.local_equation p hp).self_of_nhds.2.1 - t * hRel
    rw [hEq]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hψ)
  have hRΦ : r ∘ C.affine.primitive =ᶠ[𝓝 t] id := by
    have hGraph : C.affine.graph p = t := C.affine.graph_apply p
    have hGt : t ∈ C.affine.graph.target := hGraph ▸ C.affine.graph.map_source (C.affine.source_subset hp)
    have hP : C.affine.graph.symm t = p := hGraph ▸ C.affine.graph.left_inv (C.affine.source_subset hp)
    have hG : Tendsto C.affine.graph.symm (𝓝 t) (𝓝 p) := hP ▸ C.affine.graph.symm.continuousAt hGt
    have hU : C.chart.symm z ∈ U.target :=
      ((C.chart_source _).mp (C.chart.map_target hz)).1
    have hCent : U p = C.chart.symm z := U.right_inv hU
    have hContU : ContinuousAt U p := U.continuousAt (U.map_target hU)
    filter_upwards [(hContU.tendsto.comp hG).eventually (C.chart.open_source.eventually_mem
        (hCent ▸ C.chart.map_target hz)),
      C.affine.graph.open_target.eventually_mem hGt, C.affine.local_data p hp] with w hw hwG hData
    let q := C.affine.graph.symm w
    have hqU : q ∈ U.source := by
      change q ∈ (fermatAffineInclusion C.index).source
      rw [fermatAffineInclusion, (fermatProjectiveCyclicChart_isOpenEmbedding C.index).toOpenPartialHomeomorph_source]
      trivial
    have hInv : U.symm (U q) = q := U.left_inv hqU
    change U q ∈ C.chart.source at hw
    have hwChart : C.chart (U q) = C.affine.primitive w := by
      rw [C.chart_apply, show (fermatAffineInclusion C.index).symm (U q) = q from hInv,
        C.affine.chart_apply, show q.val.1 = w from congrArg Prod.fst hData.1]
    change r (C.affine.primitive w) = w
    rw [← hwChart]
    change (U.symm (C.chart.symm (C.chart (U q)))).val.1 = w
    rw [C.chart.left_inv hw, hInv]
    exact congrArg Prod.fst hData.1
  have hR : AnalyticAt ℂ r z := by
    rw [← hΦz]
    exact (analyticAt_comp_iff_of_deriv_ne_zero hφAnalytic hφD).mp (analyticAt_id.congr hRΦ.symm)
  have hRd : deriv r z ≠ 0 := by
    have h := hRΦ.deriv_eq
    rw [deriv_comp t (hΦz ▸ hR.differentiableAt) hφAnalytic.differentiableAt, deriv_id', hΦz] at h
    exact (mul_ne_zero_iff.mp (h.trans_ne one_ne_zero)).1
  let s (w : ℂ) := (a w).val.2
  have hS : AnalyticAt ℂ s z := by
    have hψA : AnalyticAt ℂ C.affine.branch t := (C.affine.local_data p hp).self_of_nhds.2.1
    exact (hψA.comp hR).congr
      ((C.chart.open_target.eventually_mem hz).mono fun w hw => C.affine.branch_at (a w) (hSrc w hw))
  let v (w : ℂ) : Fin 3 → ℂ :=
    complexProjectiveChartVector C.index ((fermatCyclicAffinePairHomeomorph C.index).symm (r w, s w))
  have hZero (w : ℂ) : v w C.index = 1 := by simp [v, complexProjectiveChartVector]
  have hFirst (w : ℂ) : v w (C.index + 1) = r w := by
    rcases C with ⟨i, D⟩
    fin_cases i <;> rfl
  have hSecond (w : ℂ) : v w (C.index + 2) = s w := by
    rcases C with ⟨i, D⟩
    fin_cases i <;> rfl
  refine ⟨v, ?_, ?_, hZero, ?_⟩
  · apply AnalyticAt.pi
    intro j
    have hCases (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hCases C.index j with hj | hj | hj
    · rw [hj]
      exact analyticAt_const.congr (Filter.Eventually.of_forall fun w => (hZero w).symm)
    · rw [hj]
      exact hR.congr (Filter.Eventually.of_forall fun w => (hFirst w).symm)
    · rw [hj]
      exact hS.congr (Filter.Eventually.of_forall fun w => (hSecond w).symm)
  · filter_upwards [C.chart.open_target.eventually_mem hz] with w hw
    have hRep : v w ≠ 0 := by
      intro h
      exact one_ne_zero ((hZero w).symm.trans (congrFun h C.index))
    refine ⟨hRep, ?_⟩
    have hU : C.chart.symm w ∈ U.target :=
      ((C.chart_source _).mp (C.chart.map_target hw)).1
    rw [← fermatAffineInclusion_right_inv hU]
    rfl
  · simpa only [hFirst] using hRd

end

end Uniruledness.AbelianCover

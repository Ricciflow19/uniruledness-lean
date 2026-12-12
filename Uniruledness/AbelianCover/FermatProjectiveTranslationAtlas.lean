import Uniruledness.AbelianCover.FermatAffineTranslationChart
import Uniruledness.AbelianCover.FermatCyclicTransitionPoints

/-!
# A translation atlas on the projective Fermat curve
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped Topology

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

end

end Uniruledness.AbelianCover

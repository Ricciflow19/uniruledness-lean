import Uniruledness.AbelianCover.CompactOrbitChartGluing

/-! Glue two compatible height profiles along a compact,
injectively parametrized interval. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {D Z M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace M] [ChartedSpace D M] [T2Space M]

private abbrev Model (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := 𝓘(ℝ, V)

set_option maxHeartbeats 4500000 in
/-- Two height charts that agree near their common central
point glue along a larger compact arc. The glued chart
retains both germs, including at the joining parameter. -/
theorem exists_glued_two_height_charts_along_compact_arc
    (f : M → ℝ) (h : ℝ → ℝ) (Q : Z → ℝ)
    {l c u : ℝ} (hlc : l ≤ c) (hcu : c ≤ u)
    (γ : ℝ → M) (hγ : InjOn γ (Icc l u))
    (T₀ T₁ : OpenPartialHomeomorph (ℝ × Z) M)
    (hT₀ : ContMDiffOn (Model (ℝ × Z)) (Model D) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model D) (Model (ℝ × Z)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (Model (ℝ × Z)) (Model D) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model D) (Model (ℝ × Z)) ∞ T₁.symm T₁.target)
    (hL : ∀ t ∈ Icc l c, (t, 0) ∈ T₀.source ∧ T₀ (t, 0) = γ t)
    (hR : ∀ t ∈ Icc c u, (t, 0) ∈ T₁.source ∧ T₁ (t, 0) = γ t)
    (hAgree : (T₀ : ℝ × Z → M) =ᶠ[𝓝 (c, 0)] T₁)
    (hHeight₀ : ∀ z ∈ T₀.source, f (T₀ z) = h z.1 + Q z.2)
    (hHeight₁ : ∀ z ∈ T₁.source, f (T₁ z) = h z.1 + Q z.2) :
    ∃ (r : ℝ) (U : Set ℝ) (T : OpenPartialHomeomorph (ℝ × Z) M),
      0 < r ∧ IsOpen U ∧ Icc l u ⊆ U ∧ T.source = U ×ˢ ball 0 r ∧
      ContMDiffOn (Model (ℝ × Z)) (Model D) ∞ T T.source ∧
      ContMDiffOn (Model D) (Model (ℝ × Z)) ∞ T.symm T.target ∧
      (∀ t ∈ Icc l u, T (t, 0) = γ t) ∧
      (∀ z ∈ T.source, f (T z) = h z.1 + Q z.2) ∧
      (∀ t ∈ Icc l c, (T : ℝ × Z → M) =ᶠ[𝓝 (t, 0)] T₀) ∧
      ∀ t ∈ Icc c u, (T : ℝ × Z → M) =ᶠ[𝓝 (t, 0)] T₁ := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp hAgree
  let V₀ := T₀.source ∩ (Iio (c + δ) ×ˢ ball (0 : Z) δ)
  let V₁ := T₁.source ∩ (Ioi (c - δ) ×ˢ ball (0 : Z) δ)
  let A : Bool → OpenPartialHomeomorph (ℝ × Z) M
    | false => T₀
    | true => T₁
  let V : Bool → Set (ℝ × Z)
    | false => V₀
    | true => V₁
  have hV (j : Bool) : IsOpen (V j) := by
    cases j
    · exact T₀.open_source.inter (isOpen_Iio.prod isOpen_ball)
    · exact T₁.open_source.inter (isOpen_Ioi.prod isOpen_ball)
  have hSub (j : Bool) : V j ⊆ (A j).source := by cases j <;> exact inter_subset_left
  have hAS (j : Bool) : ContMDiffOn (Model (ℝ × Z)) (Model D) ∞ (A j) (A j).source := by
    cases j
    · exact hT₀
    · exact hT₁
  have hASi (j : Bool) : ContMDiffOn (Model D) (Model (ℝ × Z)) ∞ (A j).symm (A j).target := by
    cases j
    · exact hTi₀
    · exact hTi₁
  have hCompat : EqOn T₀ T₁ (V₀ ∩ V₁) := by
    intro z hz
    have hLZ : c - δ < z.1 := hz.2.2.1
    have hRZ : z.1 < c + δ := hz.1.2.1
    apply hBall
    rw [← ball_prod_same]
    refine ⟨?_, hz.1.2.2⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hPairs (i j : Bool) : EqOn (A i) (A j) (V i ∩ V j) := by
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact hCompat
    · exact fun z hz => (hCompat ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
  have hAxisL (t : ℝ) (ht : t ∈ Icc l c) : (t, 0) ∈ V₀ :=
    ⟨(hL t ht).1, ht.2.trans_lt (lt_add_of_pos_right _ hδ), mem_ball_self hδ⟩
  have hAxisR (t : ℝ) (ht : t ∈ Icc c u) : (t, 0) ∈ V₁ :=
    ⟨(hR t ht).1, (sub_lt_self _ hδ).trans_le ht.1, mem_ball_self hδ⟩
  have hCover (t : ℝ) (ht : t ∈ Icc l u) : ∃ j, (t, (0 : Z)) ∈ V j := by
    rcases le_total t c with he | he
    · exact ⟨false, hAxisL t ⟨ht.1, he⟩⟩
    · exact ⟨true, hAxisR t ⟨he, ht.2⟩⟩
  have hCenter (j : Bool) (t : ℝ) (ht : t ∈ Icc l u) (hz : (t, 0) ∈ V j) :
      A j (t, 0) = γ t := by
    rcases le_total t c with he | he
    · have h := hL t ⟨ht.1, he⟩
      exact (hPairs j false (show (t, 0) ∈ V j ∩ V false from ⟨hz, hAxisL t ⟨ht.1, he⟩⟩)).trans h.2
    · have h := hR t ⟨he, ht.2⟩
      exact (hPairs j true (show (t, 0) ∈ V j ∩ V true from ⟨hz, hAxisR t ⟨he, ht.2⟩⟩)).trans h.2
  obtain ⟨r, U, T, hr, hU, hKU, hTS, hVUnion, hT, hTi, hTC, hPatch⟩ :=
    exists_glued_chart_along_compact_orbit A V hV hSub hAS hASi hPairs isCompact_Icc γ hγ hCover hCenter
  refine ⟨r, U, T, hr, hU, hKU, hTS, hT, hTi, hTC, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hVUnion hz)
    rw [hPatch j ⟨hz, hj⟩]
    cases j
    · exact hHeight₀ z (hSub false hj)
    · exact hHeight₁ z (hSub true hj)
  · intro t ht
    have hz : (t, (0 : Z)) ∈ T.source :=
      hTS.symm ▸ ⟨hKU ⟨ht.1, ht.2.trans hcu⟩, mem_ball_self hr⟩
    filter_upwards [T.open_source.eventually_mem hz, (hV false).eventually_mem (hAxisL t ht)] with z hz₀ hz₁
    exact hPatch false ⟨hz₀, hz₁⟩
  · intro t ht
    have hz : (t, (0 : Z)) ∈ T.source :=
      hTS.symm ▸ ⟨hKU ⟨hlc.trans ht.1, ht.2⟩, mem_ball_self hr⟩
    filter_upwards [T.open_source.eventually_mem hz, (hV true).eventually_mem (hAxisR t ht)] with z hz₀ hz₁
    exact hPatch true ⟨hz₀, hz₁⟩

end

end Uniruledness.AbelianCover

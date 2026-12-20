import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Compact transverse regions that reach a fixed intermediate height. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped Topology

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The transverse rectangle includes enough negative or positive room
to reach the chosen height, plus the prescribed slack. -/
def morseHeightWidthRegion (h : ℝ → ℝ) (m ε l u : ℝ) : Set (ℝ × (E × V)) :=
  {z | z.1 ∈ Icc l u ∧
    z.2.1 ∈ closedBall 0 (Real.sqrt (max (h z.1 - m) 0 + ε)) ∧
    z.2.2 ∈ closedBall 0 (Real.sqrt (max (m - h z.1) 0 + ε))}

private def morseWidthParam (h : ℝ → ℝ) (m : ℝ) (z : ℝ × (ℝ × (E × V))) : ℝ × (E × V) :=
  (z.2.1, Real.sqrt (max (h z.2.1 - m) 0 + z.1) • z.2.2.1,
    Real.sqrt (max (m - h z.2.1) 0 + z.1) • z.2.2.2)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem continuous_morseWidthParam {h : ℝ → ℝ} (hh : Continuous h) (m : ℝ) :
    Continuous (morseWidthParam (E := E) (V := V) h m) := by
  let t : ℝ × (ℝ × (E × V)) → ℝ := fun z => z.2.1
  have ht : Continuous t := continuous_fst.comp continuous_snd
  have hHeight := hh.comp ht
  have hA : Continuous (fun z : ℝ × (ℝ × (E × V)) => Real.sqrt (max (h z.2.1 - m) 0 + z.1)) :=
    Real.continuous_sqrt.comp (((hHeight.sub continuous_const).max continuous_const).add continuous_fst)
  have hB : Continuous (fun z : ℝ × (ℝ × (E × V)) => Real.sqrt (max (m - h z.2.1) 0 + z.1)) :=
    Real.continuous_sqrt.comp (((continuous_const.sub hHeight).max continuous_const).add continuous_fst)
  exact ht.prodMk ((hA.smul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
    (hB.smul (continuous_snd.comp (continuous_snd.comp continuous_snd))))

private theorem mem_closedBall_scale_unit {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {a : ℝ} (ha : 0 ≤ a) {z : Z} (hz : z ∈ closedBall 0 a) :
      ∃ v ∈ closedBall (0 : Z) 1, a • v = z := by
    have hNorm := mem_closedBall_zero_iff.mp hz
    rcases ha.eq_or_lt with he | hp
    · have hz₀ := norm_eq_zero.mp (le_antisymm (he ▸ hNorm) (norm_nonneg z))
      exact ⟨0, mem_closedBall_self zero_le_one, by simp [hz₀]⟩
    · refine ⟨a⁻¹ • z, mem_closedBall_zero_iff.mpr ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha), inv_mul_eq_div, div_le_one hp]
        exact hNorm
      · rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem mem_morseWidthParam_image {h : ℝ → ℝ} {m ε t : ℝ}
    {x : E} {y : V} (hx : x ∈ closedBall 0 (Real.sqrt (max (h t - m) 0 + ε)))
    (hy : y ∈ closedBall 0 (Real.sqrt (max (m - h t) 0 + ε))) :
    ∃ v ∈ closedBall (0 : E) 1, ∃ w ∈ closedBall (0 : V) 1,
      morseWidthParam h m (ε, t, v, w) = (t, x, y) := by
  obtain ⟨v, hv, hAv⟩ := mem_closedBall_scale_unit (Real.sqrt_nonneg _) hx
  obtain ⟨w, hw, hBw⟩ := mem_closedBall_scale_unit (Real.sqrt_nonneg _) hy
  exact ⟨v, hv, w, hw, Prod.ext rfl (Prod.ext hAv hBw)⟩

/-- The width core is compact on a compact interval with a continuous profile. -/
theorem isCompact_morseHeightWidthRegion {h : ℝ → ℝ} (hh : Continuous h) (m ε l u : ℝ) :
    IsCompact (morseHeightWidthRegion (E := E) (V := V) h m ε l u) := by
  let F (z : ℝ × (E × V)) := morseWidthParam h m (ε, z)
  let S := Icc l u ×ˢ (closedBall (0 : E) 1 ×ˢ closedBall (0 : V) 1)
  have hF : Continuous F := (continuous_morseWidthParam hh m).comp (continuous_const.prodMk continuous_id)
  have hS : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have he : morseHeightWidthRegion h m ε l u = F '' S := by
    ext z
    rcases z with ⟨t, x, y⟩
    constructor
    · rintro ⟨ht, hx, hy⟩
      obtain ⟨v, hv, w, hw, he⟩ := mem_morseWidthParam_image (h := h) (m := m) (ε := ε) (t := t) hx hy
      exact ⟨(t, v, w), ⟨ht, hv, hw⟩, he⟩
    · rintro ⟨⟨s, v, w⟩, ⟨ht, hv, hw⟩, he⟩
      rw [← he]
      refine ⟨ht, mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
      · change ‖Real.sqrt (max (h s - m) 0 + ε) • v‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (mem_closedBall_zero_iff.mp hv)
      · change ‖Real.sqrt (max (m - h s) 0 + ε) • w‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (mem_closedBall_zero_iff.mp hw)
  rw [he]
  exact hS.image hF

set_option maxHeartbeats 5400000 in
/-- An open chart containing the zero-slack core contains a single
strictly positive transverse margin on a slightly longer interval. -/
theorem exists_widened_morse_height_width_region
    {h : ℝ → ℝ} (hh : Continuous h) {m l u : ℝ} (hlu : l ≤ u)
    {O : Set (ℝ × (E × V))} (hO : IsOpen O)
    (hCore : morseHeightWidthRegion h m 0 l u ⊆ O) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), morseHeightWidthRegion h m ε (l - δ) (u + δ) ⊆ O := by
  let K := closedBall (0 : E) 1 ×ˢ closedBall (0 : V) 1
  let F := morseWidthParam (E := E) (V := V) h m
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF : Continuous F := continuous_morseWidthParam hh m
  have hOpen : IsOpen (F ⁻¹' O) := hO.preimage hF
  have hBase : ({0} : Set ℝ) ×ˢ (Icc l u ×ˢ K) ⊆ F ⁻¹' O := by
    rintro ⟨e, t, x, y⟩ ⟨he, ht, hx, hy⟩
    change e = 0 at he
    subst e
    apply hCore
    refine ⟨ht, mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · change ‖Real.sqrt (max (h t - m) 0 + 0) • x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (mem_closedBall_zero_iff.mp hx)
    · change ‖Real.sqrt (max (m - h t) 0 + 0) • y‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (mem_closedBall_zero_iff.mp hy)
  obtain ⟨U, W, hU, _, h0U, hKsub, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc.prod hK) hOpen hBase
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0U (mem_singleton _)))
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  have hεU : ε ∈ U := hBall (mem_ball_zero_iff.mpr (by
    rw [Real.norm_of_nonneg hε.le]; exact half_lt_self hr))
  let O' := (fun z : ℝ × (E × V) => F (ε, z)) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (hF.comp (continuous_const.prodMk continuous_id))
  have hSub : Icc l u ×ˢ K ⊆ O' := fun z hz => hUW ⟨hεU, hKsub hz⟩
  obtain ⟨W', K', hW', _, hIW, hKK, hWK⟩ := generalized_tube_lemma isCompact_Icc hK hO' hSub
  obtain ⟨d₀, hd₀, hL⟩ := Metric.mem_nhds_iff.mp (hW'.mem_nhds (hIW ⟨le_rfl, hlu⟩))
  obtain ⟨d₁, hd₁, hR⟩ := Metric.mem_nhds_iff.mp (hW'.mem_nhds (hIW ⟨hlu, le_rfl⟩))
  let δ := min d₀ d₁ / 2
  have hδ : 0 < δ := half_pos (lt_min hd₀ hd₁)
  have hδ₀ : δ < d₀ := (half_lt_self (lt_min hd₀ hd₁)).trans_le (min_le_left _ _)
  have hδ₁ : δ < d₁ := (half_lt_self (lt_min hd₀ hd₁)).trans_le (min_le_right _ _)
  refine ⟨ε, hε, δ, hδ, ?_⟩
  rintro ⟨t, x, y⟩ ⟨ht, hx, hy⟩
  have htW : t ∈ W' := by
    by_cases ht₀ : t < l
    · apply hL
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht₀.le)]
      linarith [ht.1]
    by_cases ht₁ : u < t
    · apply hR
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁.le)]
      linarith [ht.2]
    exact hIW ⟨le_of_not_gt ht₀, le_of_not_gt ht₁⟩
  obtain ⟨v, hv, w, hw, he⟩ := mem_morseWidthParam_image hx hy
  exact he ▸ (hWK ⟨htW, hKK ⟨hv, hw⟩⟩ : F (ε, t, v, w) ∈ O)

end

end Uniruledness.AbelianCover

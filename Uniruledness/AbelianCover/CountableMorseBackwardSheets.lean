import Uniruledness.AbelianCover.MorseGradientAsymptoticAxes
import Uniruledness.AbelianCover.MorseGradientStableDisks
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! A backward Morse limit sheet is the countable union of
forward images of a small positive Morse disk. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 5500000 in
/-- The points whose backward trajectory converges to a
Morse point are exactly the union of integer forward
translates of its small positive disk. Each translate is
smooth on the open disk. -/
theorem exists_countable_smooth_cover_of_morse_backward_sheet
    (c : OpenPartialHomeomorph M (E × V)) {p : M} (h₀ : c p = 0)
    (hci : ContMDiffOn (Model (E × V)) (Model D) ∞ c.symm c.target)
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model D).prod R) (Model D) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x) (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) (hUS : U ⊆ c.source)
    (hModel : ∀ z : E × V, ∀ {a b : ℝ}, (0 : ℝ) ∈ Ioo a b →
      (∀ t ∈ Ioo a b, quadraticMorseGradientFlow t z ∈ c.target ∧
        c.symm (quadraticMorseGradientFlow t z) ∈ U) →
      ∀ t ∈ Ioo a b, Φ (c.symm z, t) = c.symm (quadraticMorseGradientFlow t z)) :
    ∃ r > 0, let B : Opens V := ⟨ball 0 r, isOpen_ball⟩
      let e (n : ℕ) (v : B) := Φ (c.symm (0, v.val), n)
      (∀ n, ContMDiff (Model V) (Model D) ∞ (e n)) ∧
      {x | Tendsto (fun t => Φ (x, t)) atBot (𝓝 p)} = ⋃ n, range (e n) := by
  have hp := hUS hpU
  obtain ⟨ε, hε, _, hUnstable⟩ :=
    exists_morseGradientFlow_stable_unstable_disks c hp h₀ Φ hU hpU hUS hModel
  have hAt : (0 : E × V) ∈ c.target := h₀ ▸ c.map_source hp
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds hAt)
  let r := min ε δ
  have hr := lt_min hε hδ
  let B : Opens V := ⟨ball 0 r, isOpen_ball⟩
  let e (n : ℕ) (v : B) := Φ (c.symm (0, v.val), n)
  have hBnorm (v : B) : ‖v.val‖ < r := mem_ball_zero_iff.mp v.property
  have hBchart (v : B) : ((0 : E), v.val) ∈ c.target := by
    apply hBall
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact (hBnorm v).trans_le (min_le_right _ _)
  have hSmooth (n : ℕ) : ContMDiff (Model V) (Model D) ∞ (e n) := by
    have hVal : ContMDiff (Model V) (Model V) ∞ (Subtype.val : B → V) := contMDiff_subtype_val
    have hPlane : ContMDiff (Model V) (Model (E × V)) ∞ (fun v : B => ((0 : E), v.val)) :=
      (ContinuousLinearMap.inr ℝ E V).contDiff.contMDiff.comp hVal
    have hTime : ContMDiff (Model V) R ∞ (fun _ : B => (n : ℝ)) := contMDiff_const
    exact hΦ.comp ((hci.comp_contMDiff hPlane hBchart).prodMk hTime)
  refine ⟨r, hr, hSmooth, ?_⟩
  ext x
  constructor
  · intro hx
    have hLim : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p) := hx
    have hAxis := eventually_morseGradientFlow_on_positive_axis c Φ hZero hAdd hU hUS hModel hpU h₀ hLim
    have hStay := hLim.eventually (c.open_source.eventually_mem hp)
    have hc := c.continuousOn.continuousAt (c.open_source.mem_nhds hp)
    have hSmall : ∀ᶠ t in atBot, (c (Φ (x, t))).2 ∈ ball 0 r := by
      have hT : Tendsto (fun t => (c (Φ (x, t))).2) atBot (𝓝 ((c p).2)) :=
        (continuousAt_snd.comp hc).tendsto.comp hLim
      rw [h₀, Prod.snd_zero] at hT
      exact hT.eventually (Metric.ball_mem_nhds 0 hr)
    have hNat : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, hz, hv⟩ := (hNat.eventually (hStay.and (hAxis.and hSmall))).exists
    let v : B := ⟨(c (Φ (x, -(n : ℝ)))).2, hv⟩
    have hEq : c.symm ((0 : E), v.val) = Φ (x, -(n : ℝ)) := by
      have he : ((0 : E), v.val) = c (Φ (x, -(n : ℝ))) := Prod.ext hz.symm rfl
      rw [he, c.left_inv hn]
    apply mem_iUnion.mpr
    refine ⟨n, v, ?_⟩
    change Φ (c.symm (0, v.val), (n : ℝ)) = x
    rw [hEq, ← hAdd, neg_add_cancel, hZero]
  · intro hx
    obtain ⟨n, v, rfl⟩ := mem_iUnion.mp hx
    exact tendsto_atBot_orbit_of_time_shift Φ hAdd
      (hUnstable v.val ((hBnorm v).trans_le (min_le_left _ _))).2 (n : ℝ)

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.TransverseHeightHitAvoidingMorsePoints
import Uniruledness.AbelianCover.TransportedNegativeMorseDisk
import Uniruledness.AbelianCover.MorseGradientStableDisks

/-! A complete descending disk transports across a compact band of
intervening critical points if it has no backward connection to them. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {D E V M : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M]

set_option maxHeartbeats 8500000 in
/-- Construct one smooth quadratic disk chart containing the entire
negative disk down to the prescribed height. Every point on the disk
still has the specified critical point as its forward limit. -/
theorem exists_transported_full_negative_morse_disk_avoiding_lower_critical_points
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (A : CompactGradientLikeFlow (D := D) f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hDistinct : InjOn f {y | mfderiv (J D) R f y = 0})
    (q : M) (hqCrit : mfderiv (J D) R f q = 0) {k : ℝ} (hk : k < f q)
    (hPos : ∀ y, f y ∈ Icc k (f q) → mfderiv (J D) R f y ≠ 0 →
      (0 : ℝ) < mfderiv (J D) R f y (A.field y))
    (hFixed : ∀ y, mfderiv (J D) R f y = 0 → ∀ t, A.flow (y, t) = y)
    (hNone : ∀ y p, f p ∈ Ico k (f q) → mfderiv (J D) R f p = 0 →
      Tendsto (fun t => A.flow (y, t)) atTop (𝓝 q) →
      ¬ Tendsto (fun t => A.flow (y, t)) atBot (𝓝 p))
    (c : OpenPartialHomeomorph M (E × V)) (h₀ : c q = 0)
    (hc : ContMDiffOn (J D) (J (E × V)) ∞ c c.source)
    (hci : ContMDiffOn (J (E × V)) (J D) ∞ c.symm c.target)
    (hHeight : ∀ y ∈ c.source, f y = f q + quadraticMorseFunction (c y))
    {U : Set M} (hU : IsOpen U) (hqU : q ∈ U) (hUS : U ⊆ c.source)
    (hMatch : ∀ y ∈ U, A.field y = morseChartGradientField c y) :
    ∃ ρ > 0, ∃ T : OpenPartialHomeomorph (E × V) M,
      closedBall (0 : E) (Real.sqrt (f q - k)) ×ˢ closedBall (0 : V) ρ ⊆ T.source ∧
      ContMDiffOn (J (E × V)) (J D) ∞ T T.source ∧
      ContMDiffOn (J D) (J (E × V)) ∞ T.symm T.target ∧
      T 0 = q ∧ (∀ z ∈ T.source, f (T z) = quadraticMorseHeight (f q) z) ∧
      (T : E × V → M) =ᶠ[𝓝 0] c.symm ∧
      (∀ z ∈ T.source, MorseDiskChartAlignedAt T A.field z) ∧
      ∀ x ∈ closedBall (0 : E) (Real.sqrt (f q - k)),
        Tendsto (fun t => A.flow (T (x, 0), t)) atTop (𝓝 q) := by
  obtain ⟨ε, hε, hStable, _⟩ := exists_morseGradientFlow_stable_unstable_disks c (hUS hqU) h₀
    A.flow hU hqU hUS (morseGradientFlow_eq_quadratic_in_chart_interval c hci A.field A.smooth_field
      A.flow A.flow_zero A.integral_curve hMatch)
  let U' := U ∩ c ⁻¹' ball (0 : E × V) ε
  have hU' : IsOpen U' := (c.continuousOn.mono hUS).isOpen_inter_preimage hU isOpen_ball
  have hqU' : q ∈ U' := ⟨hqU, show c q ∈ ball 0 ε from h₀.symm ▸ mem_ball_self hε⟩
  have hU'S : U' ⊆ c.source := inter_subset_left.trans hUS
  let B := closedBall (0 : E) (Real.sqrt (f q - k))
  have hB : IsCompact B := isCompact_closedBall _ _
  have hB₀ : (0 : E) ∈ B := mem_closedBall_self (Real.sqrt_nonneg _)
  have hReach (x : E) (hx : x ∈ B) (hx₀ : x ≠ 0) (t : ℝ) :
      let z := quadraticMorseGradientFlow t (x, (0 : V))
      ‖z.1‖ ≤ ‖x‖ → z ∈ c.target → c.symm z ∈ U' →
      (c.symm z, f q - ‖x‖ ^ 2) ∈ transverseFlowHeightDomain f A.field A.flow := by
    intro z hNorm hz hzU
    have hZ : z.2 = 0 := by simp [z, quadraticMorseGradientFlow]
    have hz₀ : z.1 ≠ 0 := smul_ne_zero (Real.exp_ne_zero (-t)) hx₀
    let y := c.symm z
    let b := f q - ‖x‖ ^ 2
    have hY : f y = f q - ‖z.1‖ ^ 2 := by
      rw [hHeight _ (c.map_target hz), c.right_inv hz]
      simp [quadraticMorseFunction, hZ, sub_eq_add_neg]
    have hYb : b ≤ f y := by
      rw [hY]
      exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg z.1) hNorm 2) _
    have hYq : f y < f q := by rw [hY]; exact sub_lt_self _ (sq_pos_of_pos (norm_pos_iff.mpr hz₀))
    have hxb : k ≤ b := by
      have hs := pow_le_pow_left₀ (norm_nonneg x) (mem_closedBall_zero_iff.mp hx) 2
      rw [Real.sq_sqrt (sub_nonneg.mpr hk.le)] at hs
      dsimp [b]
      linarith
    have hZn : ‖z.1‖ < ε := by
      have hBall : c (c.symm z) ∈ ball 0 ε := hzU.2
      rw [c.right_inv hz, mem_ball_zero_iff, Prod.norm_def, hZ, norm_zero, max_eq_left (norm_nonneg z.1)] at hBall
      exact hBall
    have hLim : Tendsto (fun s => A.flow (y, s)) atTop (𝓝 q) := by
      have he : z = (z.1, 0) := Prod.ext rfl hZ
      change Tendsto (fun s => A.flow (c.symm z, s)) atTop (𝓝 q)
      rw [he]
      exact (hStable z.1 hZn).2
    exact exists_transverse_backward_height_hit_away_from_critical_points f hf A hYb (hCompact _ _) hDistinct
      (fun w hw hc => hPos w ⟨hxb.trans hw.1, hw.2.trans hYq.le⟩ hc) hFixed
      (fun p hp hc => hNone y p ⟨hxb.trans hp.1, hp.2.trans_lt hYq⟩ hc hLim)
  obtain ⟨ρ, hρ, T, hT, hTs, hTi, hT₀, hTH, hGerm, hAlign, hOrbit⟩ :=
    exists_transported_morse_chart_over_compact_negative_set f hf A.field A.smooth_field A.flow A.smooth_flow
      A.flow_zero A.integral_curve A.flow_add A.nonnegative_height hB hB₀ c hc hci h₀ hHeight hU' hqU' hU'S
      (fun y hy => hMatch y hy.1) hReach
  refine ⟨ρ, hρ, T, hT, hTs, hTi, hT₀, hTH, hGerm, hAlign, fun x hx => ?_⟩
  by_cases hx₀ : x = 0
  · have he : T (x, 0) = q := by rw [hx₀, Prod.mk_zero_zero, hT₀]
    exact he.symm ▸ (show Tendsto (fun t => A.flow (q, t)) atTop (𝓝 q) from
      by simpa only [hFixed q hqCrit] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => q) atTop (𝓝 q)))
  · obtain ⟨a, ha, haT, haU, t, ht⟩ := hOrbit x (hT ⟨hx, mem_closedBall_self hρ.le⟩) hx₀
    have hBall : c (c.symm (a • x, (0 : V))) ∈ ball 0 ε := haU.2
    rw [c.right_inv haT, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at hBall
    rw [ht]
    exact tendsto_atTop_orbit_of_time_shift A.flow A.flow_add (hStable (a • x) hBall).2 t

end

end Uniruledness.AbelianCover

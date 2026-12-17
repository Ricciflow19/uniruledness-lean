import Uniruledness.AbelianCover.TransportedPositiveMorseDisk
import Uniruledness.AbelianCover.MorseConnectingOrbitRadialEnds
import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals

/-! The full positive and negative disks of a unique connecting orbit
can be transported to overlapping regular heights. Their images intersect
only along the connecting orbit. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {D M E V E' V' : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [TopologicalSpace M] [ChartedSpace D M] [IsManifold (J D) ∞ M] [T2Space M]

/-- Quadratic charts on the full positive and negative disks through
the prescribed regular heights, with the connecting axis explicit. -/
def HasTransportedMorseDisksOfUniqueConnection
    (f : M → ℝ) (Φ : M × ℝ → M) (x p q : M) (a b : ℝ)
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V')) : Prop :=
    ∃ (ρ₀ ρ₁ : ℝ) (P : OpenPartialHomeomorph (E × V) M) (Q : OpenPartialHomeomorph (E' × V') M),
      0 < ρ₀ ∧ 0 < ρ₁ ∧
      closedBall (0 : E) ρ₀ ×ˢ closedBall (0 : V) (Real.sqrt (b - f p)) ⊆ P.source ∧
      closedBall (0 : E') (Real.sqrt (f q - a)) ×ˢ closedBall (0 : V') ρ₁ ⊆ Q.source ∧
      ContMDiffOn (J (E × V)) (J D) ∞ P P.source ∧ ContMDiffOn (J D) (J (E × V)) ∞ P.symm P.target ∧
      ContMDiffOn (J (E' × V')) (J D) ∞ Q Q.source ∧ ContMDiffOn (J D) (J (E' × V')) ∞ Q.symm Q.target ∧
      P 0 = p ∧ Q 0 = q ∧
      (∀ z ∈ P.source, f (P z) = quadraticMorseHeight (f p) z) ∧
      (∀ z ∈ Q.source, f (Q z) = quadraticMorseHeight (f q) z) ∧
      ((P : E × V → M) =ᶠ[𝓝 0] c₀.symm) ∧ ((Q : E' × V' → M) =ᶠ[𝓝 0] c₁.symm) ∧
      (∀ v : V, ((0 : E), v) ∈ P.source → Tendsto (fun t => Φ (P (0, v), t)) atBot (𝓝 p)) ∧
      (∀ w : E', (w, (0 : V')) ∈ Q.source → Tendsto (fun t => Φ (Q (w, 0), t)) atTop (𝓝 q)) ∧
      (∀ (v : V) (w : E'), ((0 : E), v) ∈ P.source → (w, (0 : V')) ∈ Q.source →
        P (0, v) = Q (w, 0) → ∃ t, P (0, v) = Φ (x, t)) ∧
      ∃ (v : V) (w : E'), ‖v‖ = 1 ∧ ‖w‖ = 1 ∧
        (∀ s ∈ Ioc (f p) b, ∃ t, P (0, Real.sqrt (s - f p) • v) = Φ (x, t)) ∧
        (∀ s ∈ Ico a (f q), ∃ t, Q (Real.sqrt (f q - s) • w, 0) = Φ (x, t))

set_option maxHeartbeats 6500000 in
/-- The full ascending disk of the lower point and the full descending
disk of the upper point extend through any closed regular subband between
the two critical heights. A meeting of the two disks in that subband
lies on the unique connecting orbit. -/
theorem exists_transported_morse_disks_of_unique_connection
    (f : M → ℝ) (hf : ContMDiff (J D) R ∞ f)
    (W : ∀ y : M, TangentSpace (J D) y)
    (hW : ContMDiff (J D) ((J D).prod (J D)) ∞ fun y => TotalSpace.mk' D y (W y))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((J D).prod R) (J D) ∞ Φ)
    (hZero : ∀ y, Φ (y, 0) = y)
    (hFlow : ∀ y, IsMIntegralCurve (I := J D) (fun t => Φ (y, t)) W)
    (hAdd : ∀ y s t, Φ (y, s + t) = Φ (Φ (y, s), t))
    (hNonneg : ∀ y, (0 : ℝ) ≤ mfderiv (J D) R f y (W y))
    {x p q : M} (hCompact : IsCompact (f ⁻¹' Icc (f p) (f q)))
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv (J D) R f y (W y))
    (hx : f x ∈ Ioo (f p) (f q))
    (hxP : Tendsto (fun t => Φ (x, t)) atBot (𝓝 p))
    (hxQ : Tendsto (fun t => Φ (x, t)) atTop (𝓝 q))
    (hUnique : ∀ y, Tendsto (fun t => Φ (y, t)) atBot (𝓝 p) →
      Tendsto (fun t => Φ (y, t)) atTop (𝓝 q) → ∃ s, Φ (y, s) = x)
    {a b : ℝ} (ha : a ∈ Ioo (f p) (f q)) (hb : b ∈ Ioo (f p) (f q))
    (c₀ : OpenPartialHomeomorph M (E × V)) (c₁ : OpenPartialHomeomorph M (E' × V'))
    (hc₀ : ContMDiffOn (J D) (J (E × V)) ∞ c₀ c₀.source)
    (hci₀ : ContMDiffOn (J (E × V)) (J D) ∞ c₀.symm c₀.target)
    (hc₁ : ContMDiffOn (J D) (J (E' × V')) ∞ c₁ c₁.source)
    (hci₁ : ContMDiffOn (J (E' × V')) (J D) ∞ c₁.symm c₁.target)
    (hp₀ : c₀ p = 0) (hq₀ : c₁ q = 0)
    (hH₀ : ∀ y ∈ c₀.source, f y = f p + quadraticMorseFunction (c₀ y))
    (hH₁ : ∀ y ∈ c₁.source, f y = f q + quadraticMorseFunction (c₁ y))
    {U₀ U₁ : Set M} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hpU : p ∈ U₀) (hqU : q ∈ U₁)
    (hUS₀ : U₀ ⊆ c₀.source) (hUS₁ : U₁ ⊆ c₁.source)
    (hMatch₀ : ∀ y ∈ U₀, W y = morseChartGradientField c₀ y)
    (hMatch₁ : ∀ y ∈ U₁, W y = morseChartGradientField c₁ y) :
    HasTransportedMorseDisksOfUniqueConnection (D := D) f Φ x p q a b c₀ c₁ := by
  have hModel₀ := morseGradientFlow_eq_quadratic_in_chart_interval c₀ hci₀ W hW Φ hZero hFlow hMatch₀
  have hModel₁ := morseGradientFlow_eq_quadratic_in_chart_interval c₁ hci₁ W hW Φ hZero hFlow hMatch₁
  obtain ⟨r₀, hr₀, _, hLimits₀⟩ := exists_morseGradientFlow_stable_unstable_disks c₀ (hUS₀ hpU) hp₀
    Φ hU₀ hpU hUS₀ (fun z a b hStart hDom => hModel₀ z (a := a) (b := b) hStart hDom)
  obtain ⟨r₁, hr₁, hLimits₁, _⟩ := exists_morseGradientFlow_stable_unstable_disks c₁ (hUS₁ hqU) hq₀
    Φ hU₁ hqU hUS₁ (fun z a b hStart hDom => hModel₁ z (a := a) (b := b) hStart hDom)
  let O₀ := U₀ ∩ c₀ ⁻¹' ball 0 r₀
  let O₁ := U₁ ∩ c₁ ⁻¹' ball 0 r₁
  have hO₀ : IsOpen O₀ := (hc₀.continuousOn.mono hUS₀).isOpen_inter_preimage hU₀ isOpen_ball
  have hO₁ : IsOpen O₁ := (hc₁.continuousOn.mono hUS₁).isOpen_inter_preimage hU₁ isOpen_ball
  obtain ⟨ρ₀, hρ₀, P, hPD, hP, hPi, hP₀, hPH, hPG, hPRay⟩ :=
    exists_transported_quadratic_positive_morse_disk_in_compact_band f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg hCompact hb.1 hb.2 hPos c₀ hc₀ hci₀ hp₀ hH₀ hO₀
      ⟨hpU, show c₀ p ∈ ball 0 r₀ from hp₀.symm ▸ mem_ball_self hr₀⟩
      (inter_subset_left.trans hUS₀) (fun y hy => hMatch₀ y hy.1)
  obtain ⟨ρ₁, hρ₁, Q, hQD, hQ, hQi, hQ₀, hQH, hQG, _, hQRay⟩ :=
    exists_transported_quadratic_negative_morse_disk_in_compact_band f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg hCompact ha.1 ha.2 hPos c₁ hc₁ hci₁ hq₀ hH₁ hO₁
      ⟨hqU, show c₁ q ∈ ball 0 r₁ from hq₀.symm ▸ mem_ball_self hr₁⟩
      (inter_subset_left.trans hUS₁) (fun y hy => hMatch₁ y hy.1)
  have hBack (v : V) (hv : ((0 : E), v) ∈ P.source) : Tendsto (fun t => Φ (P (0, v), t)) atBot (𝓝 p) := by
    by_cases hv₀ : v = 0
    · subst v
      have he := (hLimits₀ (0 : V) (by simpa using hr₀)).2
      rw [show ((0 : E), (0 : V)) = 0 from rfl, ← hp₀, c₀.left_inv (hUS₀ hpU)] at he
      simpa only [show ((0 : E), (0 : V)) = 0 from rfl, hP₀] using he
    obtain ⟨s, hs, hSeed, hNear, t, hEq⟩ := hPRay v hv hv₀
    have hNorm : ‖s • v‖ < r₀ := by
      have he : c₀ (c₀.symm (0, s • v)) ∈ ball (0 : E × V) r₀ := hNear.2
      rw [c₀.right_inv hSeed, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at he
      exact he
    rw [hEq]
    exact (tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd _ p _).mpr (hLimits₀ _ hNorm).2
  have hForward (w : E') (hw : (w, (0 : V')) ∈ Q.source) : Tendsto (fun t => Φ (Q (w, 0), t)) atTop (𝓝 q) := by
    by_cases hw₀ : w = 0
    · subst w
      have he := (hLimits₁ (0 : E') (by simpa using hr₁)).2
      rw [show ((0 : E'), (0 : V')) = 0 from rfl, ← hq₀, c₁.left_inv (hUS₁ hqU)] at he
      simpa only [show ((0 : E'), (0 : V')) = 0 from rfl, hQ₀] using he
    obtain ⟨s, hs, hSeed, hNear, t, hEq⟩ := hQRay w hw hw₀
    have hNorm : ‖s • w‖ < r₁ := by
      have he : c₁ (c₁.symm (s • w, 0)) ∈ ball (0 : E' × V') r₁ := hNear.2
      rw [c₁.right_inv hSeed, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at he
      exact he
    rw [hEq]
    exact (tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd _ q _).mpr (hLimits₁ _ hNorm).2
  have hMeet (v : V) (w : E') (hv : ((0 : E), v) ∈ P.source) (hw : (w, (0 : V')) ∈ Q.source)
      (he : P (0, v) = Q (w, 0)) : ∃ t, P (0, v) = Φ (x, t) := by
    obtain ⟨s, hs⟩ := hUnique (P (0, v)) (hBack v hv) (he.symm ▸ hForward w hw)
    refine ⟨-s, ?_⟩
    rw [← hs, ← hAdd, add_neg_cancel, hZero]
  have hTrack {y : M} {s t : ℝ} (he : Φ (y, s) = Φ (x, t)) (u : ℝ) :
      Φ (y, u) = Φ (x, t + (-s + u)) := by
    rw [hAdd, ← he, ← hAdd, show s + (-s + u) = u by ring]
  obtain ⟨R₀, v, hR₀, hv, hRay₀⟩ := exists_morse_connecting_orbit_positive_radial_end c₀ Φ hZero hAdd
    hU₀ hUS₀ (fun z a b hStart hDom => hModel₀ z (a := a) (b := b) hStart hDom) hpU hp₀
    hxP (fun he => hx.1.ne (congrArg f he).symm)
  obtain ⟨R₁, w, hR₁, hw, hRay₁⟩ := exists_morse_connecting_orbit_negative_radial_end c₁ Φ hZero hAdd
    hU₁ hUS₁ (fun z a b hStart hDom => hModel₁ z (a := a) (b := b) hStart hDom) hqU hq₀
    hxQ (fun he => hx.2.ne (congrArg f he))
  refine ⟨ρ₀, ρ₁, P, Q, hρ₀, hρ₁, hPD, hQD, hP, hPi, hQ, hQi, hP₀, hQ₀, hPH, hQH, hPG, hQG,
    hBack, hForward, hMeet, v, w, hv, hw, ?_, ?_⟩
  · intro s hs
    let r := Real.sqrt (s - f p)
    have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hs.1)
    have hrv : ‖r • v‖ = r := by simp [norm_smul, Real.norm_of_nonneg hr.le, hv]
    have hSrc : ((0 : E), r • v) ∈ P.source := hPD
      ⟨mem_closedBall_self hρ₀.le, mem_closedBall_zero_iff.mpr
        (hrv.trans_le (Real.sqrt_le_sqrt (sub_le_sub_right hs.2 _)))⟩
    obtain ⟨d, hd, hSeed, hNear, t, ht⟩ := hPRay (r • v) hSrc (norm_ne_zero_iff.mp (hrv.trans_ne hr.ne'))
    let B := d * r
    have hB : 0 < B := mul_pos hd hr
    let A := min R₀ B / 2
    have hA : 0 < A := half_pos (lt_min hR₀ hB)
    have hSmall := half_lt_self (lt_min hR₀ hB)
    have hAB := hSmall.trans_le (min_le_right R₀ B)
    obtain ⟨_, u, hu⟩ := hRay₀ A ⟨hA, hSmall.trans_le (min_le_left R₀ B)⟩
    have hSeedNorm : ‖B • v‖ < r₀ := by
      have he : c₀ (c₀.symm (0, d • r • v)) ∈ ball (0 : E × V) r₀ := hNear.2
      rw [c₀.right_inv hSeed, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _),
        smul_smul] at he
      exact he
    let σ := Real.log (A / B)
    have hσ : σ ≤ 0 := Real.log_nonpos (div_nonneg hA.le hB.le) ((div_le_one hB).mpr hAB.le)
    have hFlowEq := (hLimits₀ (B • v) hSeedNorm).1 σ hσ
    have hExp : Real.exp σ * B = A := by
      rw [show Real.exp σ = A / B from Real.exp_log (div_pos hA hB), div_mul_cancel₀ _ hB.ne']
    rw [smul_smul, hExp, ← hu] at hFlowEq
    rw [smul_smul] at ht
    exact ⟨u + (-σ + t), ht.trans (hTrack hFlowEq t)⟩
  · intro s hs
    let r := Real.sqrt (f q - s)
    have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr hs.2)
    have hrw : ‖r • w‖ = r := by simp [norm_smul, Real.norm_of_nonneg hr.le, hw]
    have hSrc : (r • w, (0 : V')) ∈ Q.source := hQD
      ⟨mem_closedBall_zero_iff.mpr (hrw.trans_le (Real.sqrt_le_sqrt (sub_le_sub_left hs.1 _))),
        mem_closedBall_self hρ₁.le⟩
    obtain ⟨d, hd, hSeed, hNear, t, ht⟩ := hQRay (r • w) hSrc (norm_ne_zero_iff.mp (hrw.trans_ne hr.ne'))
    let B := d * r
    have hB : 0 < B := mul_pos hd hr
    let A := min R₁ B / 2
    have hA : 0 < A := half_pos (lt_min hR₁ hB)
    have hSmall := half_lt_self (lt_min hR₁ hB)
    have hAB := hSmall.trans_le (min_le_right R₁ B)
    obtain ⟨_, u, hu⟩ := hRay₁ A ⟨hA, hSmall.trans_le (min_le_left R₁ B)⟩
    have hSeedNorm : ‖B • w‖ < r₁ := by
      have he : c₁ (c₁.symm (d • r • w, 0)) ∈ ball (0 : E' × V') r₁ := hNear.2
      rw [c₁.right_inv hSeed, mem_ball_zero_iff, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        smul_smul] at he
      exact he
    let σ := Real.log (B / A)
    have hσ : 0 ≤ σ := Real.log_nonneg ((one_le_div hA).mpr hAB.le)
    have hFlowEq := (hLimits₁ (B • w) hSeedNorm).1 σ hσ
    have hExp : Real.exp (-σ) * B = A := by
      rw [show Real.exp (-σ) = A / B by rw [Real.exp_neg, Real.exp_log (div_pos hB hA), inv_div],
        div_mul_cancel₀ _ hB.ne']
    rw [smul_smul, hExp, ← hu] at hFlowEq
    rw [smul_smul] at ht
    exact ⟨u + (-σ + t), ht.trans (hTrack hFlowEq t)⟩

end

end Uniruledness.AbelianCover

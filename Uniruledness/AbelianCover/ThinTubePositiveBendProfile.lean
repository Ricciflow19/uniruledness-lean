import Uniruledness.AbelianCover.ThinTubeBendRadius

/-!
# A smooth radius profile satisfying the thin tube curvature inequality
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

private theorem thinTubeBendVelocity_half_le {ε S L u : ℝ} (hε : 0 < ε)
    (hu : 0 < u) (huS : u ≤ S) (ht : Real.log (S / u) ≤ L)
    (hSmall : deriv torpedoProfileHeight 0 * ε * L ≤ 1 / 2) :
    1 / 2 ≤ thinTubeBendVelocity ε S u := by
  have h₀ : 0 ≤ Real.log (S / u) := Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using huS))
  have hTurn := (thinTubeBendTurn_le_mul hε.le h₀).trans
    ((mul_le_mul_of_nonneg_left ht (mul_nonneg (deriv_torpedoProfileHeight_nonneg 0) hε.le)).trans hSmall)
  simp only [thinTubeBendVelocity, ite_eq_left hu]
  linarith

private theorem thinTubeBendRadius_quarter_le {ε S L s : ℝ} (hε : 0 < ε) (hS : 0 < S)
    (hs : 0 < s) (hsS : s ≤ S) (ht : Real.log (S / s) ≤ L)
    (hSmall : deriv torpedoProfileHeight 0 * ε * (L + Real.log 2) ≤ 1 / 2) :
    s / 4 ≤ thinTubeBendRadius ε S s := by
  have hC := (thinTubeBendVelocity_contDiff hε hS).continuous
  have hSlice (u : ℝ) (hu : u ∈ Icc (s / 2) s) : 1 / 2 ≤ thinTubeBendVelocity ε S u := by
    have huPos : 0 < u := (half_pos hs).trans_le hu.1
    have hRatio : S / u ≤ (S / s) * 2 := by
      calc
        _ ≤ S / (s / 2) := div_le_div_of_nonneg_left hS.le (half_pos hs) hu.1
        _ = _ := by ring
    have hLog := Real.log_le_log (div_pos hS huPos) hRatio
    rw [Real.log_mul (div_ne_zero hS.ne' hs.ne') (by norm_num)] at hLog
    exact thinTubeBendVelocity_half_le hε huPos (hu.2.trans hsS) (hLog.trans (add_le_add ht le_rfl)) hSmall
  have hIntegral := intervalIntegral.integral_mono_on (half_le_self hs.le)
    (intervalIntegrable_const (μ := volume) (c := (1 / 2 : ℝ))) (hC.intervalIntegrable (s / 2) s) hSlice
  rw [intervalIntegral.integral_const, smul_eq_mul] at hIntegral
  have hFirst : 0 ≤ ∫ u in (0 : ℝ)..(s / 2), thinTubeBendVelocity ε S u :=
    intervalIntegral.integral_nonneg (half_pos hs).le fun u _ => (thinTubeBendVelocity_bounds hε.le S u).1
  unfold thinTubeBendRadius primitiveAtZero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 (s / 2))
    (hC.intervalIntegrable (s / 2) s)]
  linarith [thinTubeBendInnerRadius_pos ε hS]

private theorem radius_le_of_log_ratio_le {S s L : ℝ} (hS : 0 < S) (hs : 0 < s)
    (h : Real.log (S / s) ≤ L) : S * Real.exp (-L) ≤ s := by
  have h' := (Real.log_le_iff_le_exp (div_pos hS hs)).mp h
  have h'' := (div_le_iff₀ hs).mp h'
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos L)).mpr (by simpa only [mul_comm] using h'')

private theorem thinTubeBendRadius_weighted_pos_on_transition {δ β M ε S : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hM : 0 < M) (hε : 0 < ε) (hS : 0 < S)
    (L : ℝ) (hL : L = 1 + 8 * M / β)
    (hSmall : deriv torpedoProfileHeight 0 * ε * (L + Real.log 2) ≤ 1 / 2)
    (hErrorSmall : 4 * M * (deriv torpedoProfileHeight 0 * ε) ≤ δ * (S * Real.exp (-L) / 4)^2 / 8)
    {s : ℝ} (hs₀ : thinTubeBendInnerRadius ε S ≤ s) (hsS : s ≤ S) :
    let ρ := thinTubeBendRadius ε S s
    let v := thinTubeBendVelocity ε S s
    δ * ρ^2 * v^2 + β * (1 - v^2) - 2 * M * |deriv (thinTubeBendVelocity ε S) s| * ρ > 0 := by
  let ρ := thinTubeBendRadius ε S s
  let v := thinTubeBendVelocity ε S s
  have hs : 0 < s := (thinTubeBendInnerRadius_pos ε hS).trans_le hs₀
  have hρ : 0 < ρ := thinTubeBendRadius_pos hε hS s
  let t := Real.log (S / s)
  let w := thinTubeBendTurn ε t
  let dw := deriv (thinTubeBendTurn ε) t
  have ht : 0 ≤ t := Real.log_nonneg ((le_div_iff₀ hs).mpr (by simpa using hsS))
  have hv : v = 1 - w := by simp [v, w, t, thinTubeBendVelocity, hs]
  have hdw : 0 ≤ dw := thinTubeBendTurn_deriv_nonneg hε.le t
  obtain ⟨hw₀, hw₁⟩ := thinTubeBendTurn_bounds hε.le t
  have hWeight : w ≤ 1 - v^2 := by
    rw [hv]
    nlinarith only [mul_nonneg hw₀ (sub_nonneg.mpr hw₁)]
  have hBase : β * w ≤ β * (1 - v^2) := mul_le_mul_of_nonneg_left hWeight hβ.le
  have hRatio : ρ / s ≤ 2 := by
    apply (div_le_iff₀ hs).mpr
    linarith [thinTubeBendRadius_le_inner_add hε hS hs.le]
  have hDeriv : |deriv (thinTubeBendVelocity ε S) s| = dw / s := by
    rw [thinTubeBendVelocity_deriv_pos_argument ε hS hs]
    exact abs_of_nonneg (div_nonneg hdw hs.le)
  have hError : 2 * M * |deriv (thinTubeBendVelocity ε S) s| * ρ ≤ 4 * M * dw := by
    calc
      _ = 2 * M * dw * (ρ / s) := by rw [hDeriv]; ring
      _ ≤ 2 * M * dw * 2 := mul_le_mul_of_nonneg_left hRatio (mul_nonneg (mul_nonneg (by norm_num) hM.le) hdw)
      _ = _ := by ring
  change 0 < δ * ρ^2 * v^2 + β * (1 - v^2) - 2 * M * |deriv (thinTubeBendVelocity ε S) s| * ρ
  by_cases hLate : L ≤ t
  · have hLt : 1 < L := by rw [hL]; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hM) hβ]
    have ht₁ := hLt.trans_le hLate
    have hFac : 4 * M / (t - 1) ≤ β / 2 := by
      apply (div_le_iff₀ (sub_pos.mpr ht₁)).mpr
      have hT : 8 * M / β ≤ t - 1 := by rw [hL] at hLate; linarith
      have hT' := (div_le_iff₀ hβ).mp hT
      linarith
    have hLateError : 4 * M * dw ≤ β / 2 * w := by
      calc
        _ ≤ 4 * M * (w / (t - 1)) := mul_le_mul_of_nonneg_left (thinTubeBendTurn_deriv_le_div hε.le ht₁) (by positivity)
        _ = (4 * M / (t - 1)) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hFac hw₀
    have hPos : 0 < δ * ρ^2 * v^2 + β / 2 * w := by
      by_cases hV : v = 0
      · have hw : w = 1 := by linarith only [hv, hV]
        rw [hV, hw]
        positivity
      · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hδ (sq_pos_of_pos hρ)) (sq_pos_of_ne_zero hV))
          (mul_nonneg (by positivity) hw₀)
    linarith only [hError, hBase, hLateError, hPos]
  · have htL : t ≤ L := (lt_of_not_ge hLate).le
    have hV : 1 / 2 ≤ v := thinTubeBendVelocity_half_le hε hs hsS
      (htL.trans (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))) hSmall
    have hWarmR := thinTubeBendRadius_quarter_le hε hS hs hsS htL hSmall
    let R := S * Real.exp (-L) / 4
    have hR : 0 < R := by dsimp [R]; positivity
    have hRρ : R ≤ ρ := (div_le_div_of_nonneg_right (radius_le_of_log_ratio_le hS hs htL) (by norm_num)).trans hWarmR
    have hV₀ : 0 ≤ v := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hV
    have hRsq : R^2 ≤ ρ^2 := (sq_le_sq₀ hR.le hρ.le).mpr hRρ
    have hVsq : (1 / 2 : ℝ)^2 ≤ v^2 := (sq_le_sq₀ (by norm_num) hV₀).mpr hV
    have hMain : δ * R^2 / 4 ≤ δ * ρ^2 * v^2 := by
      calc
        _ = (δ * R^2) * ((1 / 2 : ℝ)^2) := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hRsq hδ.le) hVsq
          (sq_nonneg (1 / 2 : ℝ)) (mul_nonneg hδ.le (sq_nonneg ρ))
    have hWarmError : 4 * M * dw ≤ δ * R^2 / 8 :=
      (mul_le_mul_of_nonneg_left (thinTubeBendTurn_deriv_le hε.le t) (by positivity)).trans hErrorSmall
    have hNotZero : 0 < δ * R^2 := mul_pos hδ (sq_pos_of_pos hR)
    have hW : 0 ≤ β * w := mul_nonneg hβ.le hw₀
    linarith only [hMain, hError, hWarmError, hNotZero, hW, hBase]

set_option maxHeartbeats 2600000 in
/-- There is a smooth radius profile with a cylindrical inner interval
and a linear outer interval that satisfies the scalar-curvature inequality
throughout the bend. All radii up to the outer matching interval can be
chosen below an arbitrary positive bound. -/
theorem exists_smooth_thinTubeBend_profile {δ β M Rmax : ℝ}
    (hδ : 0 < δ) (hβ : 0 < β) (hM : 0 < M) (hMax : 0 < Rmax) :
    ∃ (S r₀ : ℝ) (r : ℝ → ℝ),
      0 < r₀ ∧ r₀ < S ∧ ContDiff ℝ ∞ r ∧
      (∀ s, s ≤ r₀ → r s = r₀) ∧ (∀ s, S ≤ s → r s = r S + (s - S)) ∧
      (∀ s, s < 2 * S → 0 < r s ∧ r s < Rmax) ∧
      (∀ s, 0 ≤ deriv r s ∧ deriv r s ≤ 1) ∧
      ∀ s, 0 < δ * (deriv r s)^2 + (1 - (deriv r s)^2) * (β / (r s)^2) -
        2 * |deriv (deriv r) s| * (M / r s) := by
  let S := Rmax / 4
  let L := 1 + 8 * M / β
  let C := deriv torpedoProfileHeight 0
  let Q := L + Real.log 2
  let R := S * Real.exp (-L) / 4
  let E := δ * R^2 / 8
  have hS : 0 < S := div_pos hMax (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  have hC : 0 < C := torpedoProfileHeight_deriv_zero_pos
  have hQ : 0 < Q := add_pos_of_pos_of_nonneg hL (Real.log_nonneg (by norm_num))
  have hR : 0 < R := by dsimp [R]; positivity
  have hE : 0 < E := div_pos (mul_pos hδ (sq_pos_of_pos hR)) (by norm_num)
  let ε := min ((1 / 2 : ℝ) / (C * Q)) (E / (4 * M * C))
  have hSmall₀ : 0 < C * Q := mul_pos hC hQ
  have hError₀ : 0 < 4 * M * C := mul_pos (mul_pos (by norm_num) hM) hC
  have hε : 0 < ε := lt_min (div_pos (by norm_num) hSmall₀) (div_pos hE hError₀)
  have hSmall : C * ε * Q ≤ 1 / 2 := by
    calc
      _ = ε * (C * Q) := by ring
      _ ≤ _ := (le_div_iff₀ hSmall₀).mp (min_le_left _ _)
  have hError : 4 * M * (C * ε) ≤ E := by
    calc
      _ = ε * (4 * M * C) := by ring
      _ ≤ _ := (le_div_iff₀ hError₀).mp (min_le_right _ _)
  let r₀ := thinTubeBendInnerRadius ε S
  let r := thinTubeBendRadius ε S
  let v := thinTubeBendVelocity ε S
  have hv := thinTubeBendRadius_deriv hε hS
  have hr (s : ℝ) : 0 < r s := thinTubeBendRadius_pos hε hS s
  refine ⟨S, r₀, r, thinTubeBendInnerRadius_pos ε hS, thinTubeBendInnerRadius_lt hε hS,
    thinTubeBendRadius_contDiff hε hS, fun _ => thinTubeBendRadius_eq_inner hε hS,
    fun _ => thinTubeBendRadius_eq_outer hε hS, ?_, ?_, ?_⟩
  · intro s hs
    refine ⟨hr s, (thinTubeBendRadius_lt_three_mul hε hS hs).trans ?_⟩
    change 3 * (Rmax / 4) < Rmax
    linarith
  · intro s
    change 0 ≤ deriv (thinTubeBendRadius ε S) s ∧ deriv (thinTubeBendRadius ε S) s ≤ 1
    rw [hv]
    exact thinTubeBendVelocity_bounds hε.le S s
  · intro s
    have hP : 0 < δ * (r s)^2 * (v s)^2 + β * (1 - (v s)^2) - 2 * M * |deriv v s| * r s := by
      by_cases hs₀ : s < r₀
      · have hVel : v s = 0 := thinTubeBendVelocity_eq_zero hε hS hs₀.le
        have hEq : v =ᶠ[𝓝 s] fun _ => 0 :=
          (isOpen_Iio.eventually_mem (show s ∈ Iio r₀ from hs₀)).mono fun _ h => thinTubeBendVelocity_eq_zero hε hS h.le
        have hD : deriv v s = 0 := by rw [hEq.deriv_eq, deriv_const]
        simpa [hVel, hD] using hβ
      by_cases hsS : S < s
      · have hVel : v s = 1 := thinTubeBendVelocity_eq_one ε hS hsS.le
        have hEq : v =ᶠ[𝓝 s] fun _ => 1 :=
          (isOpen_Ioi.eventually_mem (show s ∈ Ioi S from hsS)).mono fun _ h => thinTubeBendVelocity_eq_one ε hS h.le
        have hD : deriv v s = 0 := by rw [hEq.deriv_eq, deriv_const]
        simpa [hVel, hD] using mul_pos hδ (sq_pos_of_pos (hr s))
      exact thinTubeBendRadius_weighted_pos_on_transition hδ hβ hM hε hS L rfl hSmall hError
        (le_of_not_gt hs₀) (le_of_not_gt hsS)
    change 0 < δ * (deriv (thinTubeBendRadius ε S) s)^2 +
      (1 - (deriv (thinTubeBendRadius ε S) s)^2) * (β / (r s)^2) -
      2 * |deriv (deriv (thinTubeBendRadius ε S)) s| * (M / r s)
    rw [hv]
    have hId : (r s)^2 *
      (δ * (v s)^2 + (1 - (v s)^2) * (β / (r s)^2) - 2 * |deriv v s| * (M / r s)) =
      δ * (r s)^2 * (v s)^2 + β * (1 - (v s)^2) - 2 * M * |deriv v s| * r s := by
      field_simp [(hr s).ne']
    exact pos_of_mul_pos_right (hId.symm ▸ hP) (sq_nonneg _)

end

end Uniruledness.AbelianCover

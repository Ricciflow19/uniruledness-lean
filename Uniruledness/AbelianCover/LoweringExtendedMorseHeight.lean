import Uniruledness.AbelianCover.ExtendedConnectingOrbitHeight
import Uniruledness.AbelianCover.SmoothLoweringMorseHeight

/-! Lower an extended Morse profile to a decreasing
profile by one compactly supported change. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff

noncomputable section

set_option maxHeartbeats 4500000 in
/-- An extended connecting profile whose right end lies
below the lower critical value has a decreasing replacement
which only lowers its heights. -/
theorem exists_smooth_lowering_of_extended_morse_height
    {a b δ l u : ℝ} (hab : a < b) (hδ : 0 ≤ δ) (hl : l < 0) (hu : 1 < u) :
    let H := extendedConnectingOrbitHeight a b δ
    H u < a → ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∉ Icc l u, β t = 0) ∧
      (∀ t, β t ≤ 0) ∧ ∀ t ∈ Icc l u, deriv H t + deriv β t < 0 := by
  dsimp only
  intro hLow
  let H := extendedConnectingOrbitHeight a b δ
  let gap := a - H u
  have hGap : 0 < gap := sub_pos.mpr hLow
  let m := gap / (4 * (u + 1))
  have hu₀ : 0 < u := zero_lt_one.trans hu
  have hU : 0 < u + 1 := add_pos hu₀ zero_lt_one
  have hm : 0 < m := div_pos hGap (mul_pos (by norm_num) hU)
  have hmEq : m * (u + 1) = gap / 4 := by
    dsimp [m]
    field_simp [hU.ne']
  let L₀ (t : ℝ) := H u + gap / 2 + m * (u - t)
  let k := max 0 (H l - L₀ l) + 1
  have hk : 0 < k := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  let A (t : ℝ) := Real.smoothTransition ((t - l) / -l)
  let L (t : ℝ) := L₀ t + k * (1 - A t)
  have hA : ContDiff ℝ ∞ A :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hAM : Monotone A := Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) (neg_nonneg.mpr hl.le))
  have hA₀ : A l = 0 := by simp [A]
  have hA₁ (t : ℝ) (ht : 0 ≤ t) : A t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (neg_pos.mpr hl)).2 (by linarith))
  have hL₀ : ContDiff ℝ ∞ L₀ :=
    contDiff_const.add (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hL : ContDiff ℝ ∞ L :=
    hL₀.add (contDiff_const.mul (contDiff_const.sub hA))
  have hL₀D (t : ℝ) : HasDerivAt L₀ (-m) t := by
    have h := (((hasDerivAt_id t).const_sub u).const_mul m).const_add (H u + gap / 2)
    simpa only [L₀, id_eq, mul_neg, mul_one] using h
  have hLD (t : ℝ) (_ : t ∈ Icc l u) : deriv L t < 0 := by
    have hD := ((hL₀D t).add (((hA.differentiable (by simp) t).hasDerivAt.const_sub 1).const_mul k)).deriv
    change deriv L t = -m + k * (-deriv A t) at hD
    rw [hD]
    exact add_neg_of_neg_of_nonpos (neg_lt_zero.mpr hm)
      (mul_nonpos_of_nonneg_of_nonpos hk.le (neg_nonpos.mpr hAM.deriv_nonneg))
  have hLLeft : H l < L l := by
    dsimp only [L]
    rw [hA₀, sub_zero, mul_one]
    have he : H l - L₀ l ≤ max 0 (H l - L₀ l) := le_max_right _ _
    dsimp [k]
    linarith
  have hLRight : H u < L u := by
    dsimp only [L, L₀]
    rw [hA₁ u hu₀.le]
    simp only [sub_self, mul_zero, add_zero]
    linarith
  have hBarrier (t : ℝ) (ht : t ∈ Icc l u) (hDer : 0 ≤ deriv H t) :
      gap / 4 ≤ H t - L t := by
    have ht₀ : 0 ≤ t :=
      le_of_not_gt (fun h => (deriv_extendedConnectingOrbitHeight_neg hab (Or.inl h)).not_ge hDer)
    have ht₁ : t ≤ 1 :=
      le_of_not_gt (fun h => (deriv_extendedConnectingOrbitHeight_neg hab (Or.inr h)).not_ge hDer)
    have hHt : a ≤ H t := by
      rw [show H t = connectingOrbitCompactHeight a b t from
        extendedConnectingOrbitHeight_eq_compact ⟨(neg_nonpos.mpr hδ).trans ht₀, ht₁.trans (le_add_of_nonneg_right hδ)⟩,
        connectingOrbitCompactHeight_initial hab.le]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (show u - t ≤ u + 1 by linarith) hm.le
    rw [hmEq] at hmul
    dsimp only [L, L₀]
    rw [hA₁ t ht₀, sub_self, mul_zero, add_zero]
    dsimp [gap] at hHt hmul ⊢
    linarith
  exact exists_smooth_lowering_height_replacement_of_barrier
    (contDiff_extendedConnectingOrbitHeight hab.le δ) hL (hl.trans (zero_lt_one.trans hu))
    (div_pos hGap (by norm_num)) hLLeft hLRight hLD hBarrier

set_option maxHeartbeats 4000000 in
/-- The dual assertion raises the profile, using the
extended left end above the upper critical height. -/
theorem exists_smooth_raising_of_extended_morse_height
    {a b δ l u : ℝ} (hab : a < b) (hδ : 0 ≤ δ) (hl : l < 0) (hu : 1 < u) :
    let H := extendedConnectingOrbitHeight a b δ
    b < H l → ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∉ Icc l u, β t = 0) ∧
      (∀ t, 0 ≤ β t) ∧ ∀ t ∈ Icc l u, deriv H t + deriv β t < 0 := by
  dsimp only
  intro hHigh
  let H := extendedConnectingOrbitHeight a b δ
  let L := extendedConnectingOrbitHeight (-b) (-a) δ
  have hRev (t : ℝ) : L (1 - t) = -H t := extendedConnectingOrbitHeight_reflect hab.le δ t
  have hLow : L (1 - l) < -b := by rw [hRev]; exact neg_lt_neg hHigh
  obtain ⟨γ, hγ, hγSupp, hγNeg, hγDer⟩ :=
    exists_smooth_lowering_of_extended_morse_height (neg_lt_neg hab) hδ
      (show 1 - u < 0 by linarith) (show 1 < 1 - l by linarith) hLow
  let β (t : ℝ) := -γ (1 - t)
  have hβ : ContDiff ℝ ∞ β := (hγ.comp (contDiff_const.sub contDiff_id)).neg
  have hTime (t : ℝ) : t ∈ Icc l u ↔ 1 - t ∈ Icc (1 - u) (1 - l) :=
    ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  refine ⟨β, hβ, ?_, fun t => neg_nonneg.mpr (hγNeg (1 - t)), ?_⟩
  · intro t ht
    exact neg_eq_zero.mpr (hγSupp _ (fun h => ht ((hTime t).2 h)))
  · intro t ht
    have hNeg : H = fun s => -L (1 - s) := funext (fun s => by rw [hRev, neg_neg])
    have hTimeD := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hLd := ((contDiff_extendedConnectingOrbitHeight (neg_le_neg hab.le) δ).differentiable (by simp) (1 - t)).hasDerivAt
    have hDerH := ((hLd.comp t hTimeD).neg).deriv
    have hDerβ := (((hγ.differentiable (by simp) (1 - t)).hasDerivAt.comp t hTimeD).neg).deriv
    change deriv (fun s => -L (1 - s)) t = -(deriv L (1 - t) * -(1 : ℝ)) at hDerH
    change deriv β t = -(deriv γ (1 - t) * -(1 : ℝ)) at hDerβ
    rw [← hNeg, mul_neg_one, neg_neg] at hDerH
    rw [mul_neg_one, neg_neg] at hDerβ
    change deriv H t + deriv β t < 0
    rw [hDerH, hDerβ]
    exact hγDer _ ((hTime t).1 ht)

end

end Uniruledness.AbelianCover

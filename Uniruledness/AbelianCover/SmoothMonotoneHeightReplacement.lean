import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A height with increasing germs at both ends of an
interval and ordered endpoint values admits an increasing
replacement of size bounded by its oscillation. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Topology

noncomputable section

private theorem positive_convex_combination {s x y : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < (1 - s) * x + s * y := by
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right x y) hs.1
  have h : min x y ≤ (1 - s) * x + s * y := by linarith
  exact (lt_min hx hy).trans_le h

set_option maxHeartbeats 4200000 in
/-- Replace a smooth profile on a compact interval by one
with strictly positive derivative. The change is supported
in the interval and its size is at most the width of a range
interval containing the original values. -/
theorem exists_smooth_monotone_height_replacement
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {a b lo hi : ℝ}
    (hab : a < b) (hOrder : h a < h b) (ha : 0 < deriv h a) (hb : 0 < deriv h b)
    (hRange : ∀ t ∈ Icc a b, h t ∈ Icc lo hi) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧
      (∀ t ∉ Icc a b, β t = 0) ∧
      ∀ t ∈ Icc a b, |β t| ≤ hi - lo ∧ 0 < deriv h t + deriv β t := by
  let m := (h b - h a) / (2 * (b - a))
  have hm : 0 < m := div_pos (sub_pos.mpr hOrder) (mul_pos (by norm_num) (sub_pos.mpr hab))
  let L (t : ℝ) := h a + (h b - h a) / 4 + m * (t - a)
  have hL : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hLDer (t : ℝ) : HasDerivAt L m t := by
    have H := (((hasDerivAt_id t).sub_const a).const_mul m).const_add (h a + (h b - h a) / 4)
    rw [mul_one] at H
    exact H
  have hLa : h a < L a := by dsimp [L]; linarith
  have hLb : L b < h b := by
    have hScale : m * (b - a) = (h b - h a) / 2 := by
      dsimp [m]
      field_simp [sub_ne_zero.mpr hab.ne']
    dsimp only [L]
    rw [hScale]
    linarith
  have hLM : Monotone L := fun t s hts => by dsimp [L]; gcongr
  have hDer := (contDiff_infty_iff_deriv.mp hh).2
  have hOpenDer : IsOpen {t : ℝ | 0 < deriv h t} := isOpen_lt continuous_const hDer.continuous
  have hA : ∀ᶠ t in 𝓝 a, 0 < deriv h t ∧ h t < L t :=
    (hOpenDer.eventually_mem ha).and
      ((isOpen_lt hh.continuous hL.continuous).eventually_mem hLa)
  have hB : ∀ᶠ t in 𝓝 b, 0 < deriv h t ∧ L t < h t :=
    (hOpenDer.eventually_mem hb).and
      ((isOpen_lt hL.continuous hh.continuous).eventually_mem hLb)
  obtain ⟨δa, hδa, hBallA⟩ := Metric.mem_nhds_iff.mp hA
  obtain ⟨δb, hδb, hBallB⟩ := Metric.mem_nhds_iff.mp hB
  let δ := min (δa / 2) (min (δb / 2) ((b - a) / 3))
  have hδ : 0 < δ := lt_min (half_pos hδa)
    (lt_min (half_pos hδb) (div_pos (sub_pos.mpr hab) (by norm_num)))
  have hδA : δ < δa := (min_le_left _ _).trans_lt (half_lt_self hδa)
  have hδB : δ < δb := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδb)
  have hSep : a + δ < b - δ := by
    have h : δ ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let A (t : ℝ) := Real.smoothTransition ((t - a) / δ)
  let B (t : ℝ) := Real.smoothTransition ((t - (b - δ)) / δ)
  have hASm : ContDiff ℝ ∞ A :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hBSm : ContDiff ℝ ∞ B :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hAM : Monotone A := Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) hδ.le)
  have hBM : Monotone B := Real.smoothTransition.monotone.comp
    (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h _) hδ.le)
  have hAR (t : ℝ) : A t ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hBR (t : ℝ) : B t ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hA₀ (t : ℝ) (ht : t ≤ a) : A t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)
  have hB₀ (t : ℝ) (ht : t ≤ b - δ) : B t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)
  have hA₁ (t : ℝ) (ht : a + δ ≤ t) : A t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))
  have hB₁ (t : ℝ) (ht : b ≤ t) : B t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by linarith))
  let β (t : ℝ) := A t * (1 - B t) * (L t - h t)
  let g (t : ℝ) := h t + β t
  have hβ : ContDiff ℝ ∞ β :=
    (hASm.mul (contDiff_const.sub hBSm)).mul (hL.sub hh)
  have hGDer (t : ℝ) : deriv g t = deriv h t + deriv β t :=
    (((hh.differentiable (by simp) t).hasDerivAt).add
      ((hβ.differentiable (by simp) t).hasDerivAt)).deriv
  refine ⟨β, hβ, ?_, ?_⟩
  · intro t ht
    by_cases hta : t ≤ a
    · simp [β, hA₀ t hta]
    · have hbt : b < t := lt_of_not_ge (fun h => ht ⟨(lt_of_not_ge hta).le, h⟩)
      simp [β, hB₁ t hbt.le]
  · intro t ht
    have hLR : L t ∈ Icc lo hi :=
      ⟨(hRange a ⟨le_rfl, hab.le⟩).1.trans (hLa.le.trans (hLM ht.1)),
        (hLM ht.2).trans (hLb.le.trans (hRange b ⟨hab.le, le_rfl⟩).2)⟩
    have hWidth : |L t - h t| ≤ hi - lo :=
      abs_le.mpr ⟨by linarith [hLR.1, (hRange t ht).2], by linarith [hLR.2, (hRange t ht).1]⟩
    have hMass : A t * (1 - B t) ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (hAR t).1 (sub_nonneg.mpr (hBR t).2), by
        calc
          A t * (1 - B t) ≤ 1 * (1 - B t) :=
            mul_le_mul_of_nonneg_right (hAR t).2 (sub_nonneg.mpr (hBR t).2)
          _ ≤ 1 := by linarith [(hBR t).1]⟩
    constructor
    · change |A t * (1 - B t) * (L t - h t)| ≤ hi - lo
      rw [abs_mul, abs_of_nonneg hMass.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hMass.2).trans hWidth
    · rw [← hGDer t]
      by_cases hta : t ≤ a + δ
      · have htBall : t ∈ ball a δa := by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith
        obtain ⟨hht, hGap⟩ := hBallA htBall
        have he : g =ᶠ[𝓝 t] fun s => h s + A s * (L s - h s) := by
          filter_upwards [Iio_mem_nhds (hta.trans_lt hSep)] with s hs
          simp [g, β, hB₀ s hs.le]
        have hhd := (hh.differentiable (by simp) t).hasDerivAt
        have hAd := (hASm.differentiable (by simp) t).hasDerivAt
        rw [he.deriv_eq]
        change 0 < deriv (h + A * (L - h)) t
        rw [(hhd.add (hAd.mul ((hLDer t).sub hhd))).deriv]
        change 0 < deriv h t + (deriv A t * (L t - h t) + A t * (m - deriv h t))
        have hPart := positive_convex_combination (hAR t) hht hm
        have hTerm := mul_nonneg (hAM.deriv_nonneg (x := t)) (sub_nonneg.mpr hGap.le)
        nlinarith
      · by_cases htb : b - δ ≤ t
        · have htBall : t ∈ ball b δb := by
            rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
            linarith
          obtain ⟨hht, hGap⟩ := hBallB htBall
          have he : g =ᶠ[𝓝 t] fun s => h s + (1 - B s) * (L s - h s) := by
            filter_upwards [Ioi_mem_nhds (lt_of_not_ge hta)] with s hs
            simp [g, β, hA₁ s hs.le]
          have hhd := (hh.differentiable (by simp) t).hasDerivAt
          have hBd := (hBSm.differentiable (by simp) t).hasDerivAt.const_sub 1
          rw [he.deriv_eq]
          change 0 < deriv (h + (fun s => 1 - B s) * (L - h)) t
          rw [(hhd.add (hBd.mul ((hLDer t).sub hhd))).deriv]
          change 0 < deriv h t + (-deriv B t * (L t - h t) + (1 - B t) * (m - deriv h t))
          have hPart := positive_convex_combination (hBR t) hm hht
          have hTerm := mul_nonneg (hBM.deriv_nonneg (x := t)) (sub_nonneg.mpr hGap.le)
          nlinarith
        · have he : g =ᶠ[𝓝 t] L := by
            filter_upwards [Ioi_mem_nhds (lt_of_not_ge hta), Iio_mem_nhds (lt_of_not_ge htb)] with s ha' hb'
            simp [g, β, hA₁ s ha'.le, hB₀ s hb'.le]
          rw [he.deriv_eq, (hLDer t).deriv]
          exact hm

end

end Uniruledness.AbelianCover

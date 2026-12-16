import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A decreasing barrier gives a compactly supported
one-sided smooth replacement of a Morse height profile. -/

namespace Uniruledness.AbelianCover

open Filter Function MeasureTheory Set Topology
open scoped ContDiff Topology

noncomputable section

private def smoothPositivePart (ε t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / ε)

private theorem hasDerivAt_smoothPositivePart (ε t : ℝ) :
    HasDerivAt (smoothPositivePart ε) (Real.smoothTransition (t / ε)) t := by
  have hC : Continuous (fun s : ℝ => Real.smoothTransition (s / ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  exact intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable _ _)
    hC.aestronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt

private theorem contDiff_smoothPositivePart (ε : ℝ) : ContDiff ℝ ∞ (smoothPositivePart ε) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (hasDerivAt_smoothPositivePart ε t).differentiableAt, ?_⟩
  rw [show deriv (smoothPositivePart ε) = fun t => Real.smoothTransition (t / ε) from
    funext fun t => (hasDerivAt_smoothPositivePart ε t).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)

private theorem smoothPositivePart_nonpos {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    smoothPositivePart ε t = 0 := by
  calc
    smoothPositivePart ε t = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : s ∈ Icc t 0 := uIcc_of_ge ht ▸ hs
      exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs'.2 hε.le)
    _ = 0 := intervalIntegral.integral_zero

private theorem smoothPositivePart_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPositivePart ε t := by
  rcases le_total t 0 with ht | ht
  · rw [smoothPositivePart_nonpos hε ht]
  · exact intervalIntegral.integral_nonneg ht (fun s _ => Real.smoothTransition.nonneg (s / ε))

private theorem smoothPositivePart_eq_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) :
    smoothPositivePart ε t = smoothPositivePart ε ε + t - ε := by
  let S (s : ℝ) := Real.smoothTransition (s / ε)
  have hS : Continuous S := Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hIntegral : (∫ s in ε..t, S s) = t - ε := by
    calc
      (∫ s in ε..t, S s) = ∫ _ in ε..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc ε t := uIcc_of_le ht ▸ hs
        exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by simpa using hs'.1))
      _ = t - ε := by simp
  have hSum := intervalIntegral.integral_add_adjacent_intervals
    (hS.intervalIntegrable (μ := volume) 0 ε) (hS.intervalIntegrable (μ := volume) ε t)
  change smoothPositivePart ε ε + (∫ s in ε..t, S s) = smoothPositivePart ε t at hSum
  rw [hIntegral] at hSum
  linarith

/-- Smooth the positive part on a prescribed window,
with the original affine functions on both sides. -/
theorem exists_smooth_positive_part_with_affine_ends {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ≤ -ε, ψ t = 0) ∧
      (∀ t ≥ ε, ψ t = t) ∧ ∀ t, 0 ≤ deriv ψ t ∧ deriv ψ t ≤ 1 := by
  let δ := ε - smoothPositivePart ε ε
  have hC : Continuous (fun x : ℝ => Real.smoothTransition (x / ε)) :=
    Real.smoothTransition.continuous.comp (continuous_id.div_const ε)
  have hLe : smoothPositivePart ε ε ≤ ε := by
    have h := intervalIntegral.integral_mono_on hε.le (hC.intervalIntegrable 0 ε)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (fun x _ => Real.smoothTransition.le_one (x / ε))
    simpa [smoothPositivePart] using h
  have hδ : 0 ≤ δ := sub_nonneg.mpr hLe
  have hδε : δ ≤ ε := sub_le_self _ (smoothPositivePart_nonneg hε ε)
  let ψ (t : ℝ) := smoothPositivePart ε (t + δ)
  refine ⟨ψ, (contDiff_smoothPositivePart ε).comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
  · intro t ht
    exact smoothPositivePart_nonpos hε (by linarith)
  · intro t ht
    change smoothPositivePart ε (t + δ) = t
    rw [smoothPositivePart_eq_of_le hε (show ε ≤ t + δ by linarith)]
    dsimp [δ]
    ring
  · intro t
    have hDer := ((hasDerivAt_smoothPositivePart ε (t + δ)).comp t
      ((hasDerivAt_id t).add_const δ)).deriv
    change deriv ψ t = Real.smoothTransition ((t + δ) / ε) * 1 at hDer
    rw [hDer, mul_one]
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Lower a given height to an intermediate value above a
cutoff. The lowering is constant near the chosen height,
vanishes below the cutoff and has derivative less than one. -/
theorem exists_smooth_height_lowering_to_value {c d a : ℝ} (hcd : c < d) (hda : d < a) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t ≤ c, θ t = 0) ∧
      (∀ t, 0 ≤ θ t ∧ 0 ≤ deriv θ t ∧ deriv θ t < 1) ∧
      a - θ a = d ∧ θ =ᶠ[𝓝 a] fun _ => θ a := by
  let ε := (d - c) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hcd) (by norm_num)
  let b := a - (d - c) / 2
  have hcb : c < b := by dsimp [b]; linarith
  have hba : b + ε < a := by dsimp [b, ε]; linarith
  let weight := (a - d) / (b - c)
  have hWeight : 0 < weight := div_pos (sub_pos.mpr hda) (sub_pos.mpr hcb)
  have hWeight' : weight < 1 := (div_lt_one (sub_pos.mpr hcb)).2 (by dsimp [b]; linarith)
  let θ (t : ℝ) := weight * (smoothPositivePart ε (t - c) - smoothPositivePart ε (t - b))
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (((contDiff_smoothPositivePart ε).comp (contDiff_id.sub contDiff_const)).sub
      ((contDiff_smoothPositivePart ε).comp (contDiff_id.sub contDiff_const)))
  have hMono : Monotone (smoothPositivePart ε) := by
    apply monotone_of_deriv_nonneg ((contDiff_smoothPositivePart ε).differentiable (by simp))
    intro t
    rw [(hasDerivAt_smoothPositivePart ε t).deriv]
    exact Real.smoothTransition.nonneg _
  have hPlateau (t : ℝ) (ht : b + ε ≤ t) : θ t = a - d := by
    dsimp [θ]
    rw [smoothPositivePart_eq_of_le hε (show ε ≤ t - c by linarith),
      smoothPositivePart_eq_of_le hε (show ε ≤ t - b by linarith)]
    rw [show smoothPositivePart ε ε + (t - c) - ε -
      (smoothPositivePart ε ε + (t - b) - ε) = b - c by ring]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hcb.ne')
  refine ⟨θ, hθ, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp [θ, smoothPositivePart_nonpos hε (sub_nonpos.mpr ht),
      smoothPositivePart_nonpos hε (sub_nonpos.mpr (ht.trans hcb.le))]
  · intro t
    have hOrder : (t - b) / ε ≤ (t - c) / ε :=
      div_le_div_of_nonneg_right (by linarith) hε.le
    refine ⟨mul_nonneg hWeight.le (sub_nonneg.mpr (hMono (by linarith))), ?_⟩
    have hDer₀ := (hasDerivAt_smoothPositivePart ε (t - c)).comp t ((hasDerivAt_id t).sub_const c)
    have hDer₁ := (hasDerivAt_smoothPositivePart ε (t - b)).comp t ((hasDerivAt_id t).sub_const b)
    have hDer := ((hDer₀.sub hDer₁).const_mul weight).deriv
    change deriv θ t = weight * (Real.smoothTransition ((t - c) / ε) * 1 -
      Real.smoothTransition ((t - b) / ε) * 1) at hDer
    rw [hDer, mul_one, mul_one]
    refine ⟨mul_nonneg hWeight.le (sub_nonneg.mpr (Real.smoothTransition.monotone hOrder)), ?_⟩
    have hOne : Real.smoothTransition ((t - c) / ε) - Real.smoothTransition ((t - b) / ε) ≤ 1 :=
      (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)
    exact (mul_le_of_le_one_right hWeight.le hOne).trans_lt hWeight'
  · rw [hPlateau a hba.le, sub_sub_cancel]
  · filter_upwards [Ioi_mem_nhds hba] with t ht
    rw [hPlateau t ht.le, hPlateau a hba.le]

set_option maxHeartbeats 5000000 in
/-- If a decreasing barrier lies below every point where
the original derivative fails to be negative, lower the
profile until it is strictly decreasing on the interval.
The lowering is supported in the interval. -/
theorem exists_smooth_lowering_height_replacement_of_barrier
    {h L : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hL : ContDiff ℝ ∞ L)
    {a b ε : ℝ} (_hab : a < b) (hε : 0 < ε)
    (ha : h a < L a) (hb : h b < L b)
    (hLD : ∀ t ∈ Icc a b, deriv L t < 0)
    (hBarrier : ∀ t ∈ Icc a b, 0 ≤ deriv h t → ε ≤ h t - L t) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t ∉ Icc a b, β t = 0) ∧
      (∀ t, β t ≤ 0) ∧ ∀ t ∈ Icc a b, deriv h t + deriv β t < 0 := by
  classical
  let β₀ (t : ℝ) := -smoothPositivePart ε (h t - L t)
  let β := (Icc a b).indicator β₀
  have hβ₀ : ContDiff ℝ ∞ β₀ := ((contDiff_smoothPositivePart ε).comp (hh.sub hL)).neg
  have hNonpos (t : ℝ) : β₀ t ≤ 0 := neg_nonpos.mpr (smoothPositivePart_nonneg hε _)
  have hZero {t : ℝ} (ht : h t ≤ L t) : β₀ t = 0 := by
    simp [β₀, smoothPositivePart_nonpos hε (sub_nonpos.mpr ht)]
  have hNear (t : ℝ) (ht : t ∈ Icc a b) : β =ᶠ[𝓝 t] β₀ := by
    by_cases hIn : t ∈ Ioo a b
    · exact (isOpen_Ioo.eventually_mem hIn).mono (fun s hs => indicator_of_mem (Ioo_subset_Icc_self hs) _)
    have hEdge : h t < L t := by
      rcases ht.1.eq_or_lt with he | he
      · rw [← he]
        exact ha
      rcases ht.2.eq_or_lt with he' | he'
      · rw [he']
        exact hb
      exact (hIn ⟨he, he'⟩).elim
    filter_upwards [(isOpen_lt hh.continuous hL.continuous).eventually_mem hEdge] with s hs
    by_cases hsI : s ∈ Icc a b
    · exact indicator_of_mem hsI _
    · rw [show β s = 0 from indicator_of_notMem hsI _, hZero hs.le]
  have hβ : ContDiff ℝ ∞ β := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ Icc a b
    · exact hβ₀.contDiffAt.congr_of_eventuallyEq (hNear t ht)
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((isClosed_Icc.isOpen_compl.eventually_mem ht).mono (fun s hs => indicator_of_notMem hs _))
  refine ⟨β, hβ, fun _ ht => indicator_of_notMem ht _, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Icc a b
    · exact (indicator_of_mem ht _).trans_le (hNonpos t)
    · exact (indicator_of_notMem ht _).trans_le le_rfl
  · intro t ht
    rw [(hNear t ht).deriv_eq]
    let A := Real.smoothTransition ((h t - L t) / ε)
    have hHd := (hh.differentiable (by simp) t).hasDerivAt
    have hLd := (hL.differentiable (by simp) t).hasDerivAt
    have hD := ((hasDerivAt_smoothPositivePart ε (h t - L t)).comp t (hHd.sub hLd)).neg
    have hEq : deriv β₀ t = -(A * (deriv h t - deriv L t)) := hD.deriv
    rw [hEq]
    by_cases hd : 0 ≤ deriv h t
    · have hA : A = 1 := Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ hε).mpr (by simpa using hBarrier t ht hd))
      rw [hA]
      linarith [hLD t ht]
    · have hA₀ : 0 ≤ A := Real.smoothTransition.nonneg _
      have hA₁ : A ≤ 1 := Real.smoothTransition.le_one _
      have hmax : max (deriv h t) (deriv L t) < 0 := max_lt (lt_of_not_ge hd) (hLD t ht)
      have h₁ := mul_le_mul_of_nonneg_left (le_max_left (deriv h t) (deriv L t)) (sub_nonneg.mpr hA₁)
      have h₂ := mul_le_mul_of_nonneg_left (le_max_right (deriv h t) (deriv L t)) hA₀
      nlinarith

end

end Uniruledness.AbelianCover

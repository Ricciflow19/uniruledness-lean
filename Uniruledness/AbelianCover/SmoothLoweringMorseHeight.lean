import Mathlib.Analysis.Calculus.ContDiff.Deriv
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

set_option maxHeartbeats 5000000 in
/-- If a decreasing barrier lies below every point where
the original derivative fails to be negative, lower the
profile until it is strictly decreasing on the interval.
The lowering is supported in the interval. -/
theorem exists_smooth_lowering_height_replacement_of_barrier
    {h L : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hL : ContDiff ℝ ∞ L)
    {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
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

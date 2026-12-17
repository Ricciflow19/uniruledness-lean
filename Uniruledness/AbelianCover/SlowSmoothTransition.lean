import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A smooth cutoff with arbitrarily small first and second derivatives. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

private theorem constant_derivatives_on_open {U : Set ℝ} (hU : IsOpen U)
    {f : ℝ → ℝ} {c : ℝ} (hEq : Set.EqOn f (fun _ => c) U) {x : ℝ} (hx : x ∈ U) :
    deriv f x = 0 ∧ deriv (deriv f) x = 0 := by
  have hD (y : ℝ) (hy : y ∈ U) : deriv f y = 0 := by
    have hE : f =ᶠ[𝓝 y] fun _ => c := (hU.eventually_mem hy).mono hEq
    rw [hE.deriv_eq, deriv_const]
  have hE : deriv f =ᶠ[𝓝 x] fun _ => 0 := (hU.eventually_mem hx).mono hD
  exact ⟨hD x hx, by rw [hE.deriv_eq, deriv_const]⟩

/-- The fixed step has bounded first and second derivatives on the real line. -/
theorem smoothTransition_derivatives_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ s, |deriv Real.smoothTransition s| ≤ B ∧ |deriv (deriv Real.smoothTransition) s| ≤ B := by
  let σ := Real.smoothTransition
  let F (s : ℝ) := |deriv σ s| + |deriv (deriv σ) s|
  have h₁ : ContDiff ℝ ∞ (deriv σ) := (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
  have h₂ : ContDiff ℝ ∞ (deriv (deriv σ)) := (contDiff_infty_iff_deriv.mp h₁).2
  have hF : Continuous F := h₁.continuous.abs.add h₂.continuous.abs
  obtain ⟨s₀, _, hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hF.continuousOn
  let B := max 1 (F s₀)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B, hB, fun s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · have h := (hMax hs).trans (le_max_right (1 : ℝ) (F s₀))
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h, (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩
  · have hAlt : s < 0 ∨ 1 < s := by
      by_cases h : 0 ≤ s
      · exact Or.inr (lt_of_not_ge (fun h₁ => hs ⟨h, h₁⟩))
      · exact Or.inl (lt_of_not_ge h)
    obtain ⟨hD, hDD⟩ : deriv σ s = 0 ∧ deriv (deriv σ) s = 0 := by
      rcases hAlt with h | h
      · exact constant_derivatives_on_open isOpen_Iio (fun y hy => Real.smoothTransition.zero_of_nonpos hy.le)
          (show s ∈ Iio (0 : ℝ) from h)
      · exact constant_derivatives_on_open isOpen_Ioi (fun y hy => Real.smoothTransition.one_of_one_le hy.le)
          (show s ∈ Ioi (1 : ℝ) from h)
    change |deriv σ s| ≤ B ∧ |deriv (deriv σ) s| ≤ B
    rw [hD, hDD, abs_zero]
    exact ⟨hB.le, hB.le⟩

/-- A smooth transition can have both its speed and acceleration bounded
by any prescribed positive number. -/
theorem exists_slow_smooth_transition {η : ℝ} (hη : 0 < η) :
    ∃ (T : ℝ) (τ : ℝ → ℝ), 0 < T ∧ ContDiff ℝ ∞ τ ∧
      (∀ s, 0 ≤ τ s ∧ τ s ≤ 1) ∧ (∀ s, s ≤ 0 → τ s = 0) ∧ (∀ s, T ≤ s → τ s = 1) ∧
      ∀ s, |deriv τ s| ≤ η ∧ |deriv (deriv τ) s| ≤ η := by
  obtain ⟨B, hB, hBound⟩ := smoothTransition_derivatives_bounded
  let κ := min 1 (η / B)
  let σ := Real.smoothTransition
  let τ (s : ℝ) := σ (κ * s)
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos hη hB)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκB : κ * B ≤ η := (le_div_iff₀ hB).mp (min_le_right _ _)
  have hSmooth : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hD (s : ℝ) : HasDerivAt τ (κ * deriv σ (κ * s)) s := by
    have hi := (hasDerivAt_id s).const_mul κ
    rw [mul_one] at hi
    have hReg : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    have h := ((hReg.differentiable (by simp) (κ * s)).hasDerivAt.comp s hi)
    change HasDerivAt τ (deriv σ (κ * s) * κ) s at h
    simpa only [mul_comm (deriv σ (κ * s)) κ] using h
  have hDEq : deriv τ = fun s => κ * deriv σ (κ * s) := funext fun s => (hD s).deriv
  have hDD (s : ℝ) : deriv (deriv τ) s = κ^2 * deriv (deriv σ) (κ * s) := by
    have hi := (hasDerivAt_id s).const_mul κ
    rw [mul_one] at hi
    have hReg := (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
    have h := (((hReg.differentiable (by simp) (κ * s)).hasDerivAt.comp s hi).const_mul κ).deriv
    rw [hDEq]
    change deriv (fun z => κ * deriv σ (κ * z)) s = κ * (deriv (deriv σ) (κ * s) * κ) at h
    rw [h]
    ring
  refine ⟨κ⁻¹, τ, inv_pos.mpr hκ, hSmooth,
    fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun s hs => Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ.le hs), ?_, ?_⟩
  · intro s hs
    apply Real.smoothTransition.one_of_one_le
    calc
      _ = κ * κ⁻¹ := (mul_inv_cancel₀ hκ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hκ.le
  · intro s
    rw [hDD s, hDEq, abs_mul, abs_mul, abs_of_pos hκ, abs_of_nonneg (sq_nonneg κ)]
    refine ⟨(mul_le_mul_of_nonneg_left (hBound (κ * s)).1 hκ.le).trans hκB, ?_⟩
    calc
      _ ≤ κ^2 * B := mul_le_mul_of_nonneg_left (hBound (κ * s)).2 (sq_nonneg κ)
      _ ≤ κ * B := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hκ₁)]) hB.le
      _ ≤ _ := hκB

end

end Uniruledness.AbelianCover

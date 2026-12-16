import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.Compact

/-! The cutoff used to lower one Morse critical value can be
chosen decreasing with derivative strictly above negative one. -/

namespace Uniruledness.AbelianCover

open Filter Set Topology
open scoped ContDiff

noncomputable section

private theorem smoothTransition_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, deriv Real.smoothTransition x ≤ B := by
  let g := deriv Real.smoothTransition
  have hg : Continuous g := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  obtain ⟨b, hb⟩ := (isCompact_Icc.image hg).bddAbove (α := ℝ)
  refine ⟨max b 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hb (mem_image_of_mem g hx)).trans (le_max_left _ _)
  · have hn : x < 0 ∨ 1 < x := by simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hn with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
        (gt_mem_nhds h).mono (fun y hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy))
      rw [he.deriv_eq, deriv_const]
      exact le_max_right _ _
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
        (lt_mem_nhds h).mono (fun y hy => Real.smoothTransition.one_of_one_le (le_of_lt hy))
      rw [he.deriv_eq, deriv_const]
      exact le_max_right _ _

/-- For any positive support radius, there is a nonnegative
smooth cutoff, positive at zero, vanishing beyond the radius,
with derivative in the interval ((-1, 0]). -/
theorem exists_morseSublevelCutoff {r : ℝ} (hr : 0 < r) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ 0 < μ 0 ∧ (∀ s, 0 ≤ μ s) ∧
      (∀ s, r ≤ s → μ s = 0) ∧ ∀ s, -1 < deriv μ s ∧ deriv μ s ≤ 0 := by
  obtain ⟨B, hB, hDer⟩ := smoothTransition_deriv_bound
  let k := r / (2 * (B + 1))
  have hk : 0 < k := by positivity
  let μ (s : ℝ) := k * (1 - Real.smoothTransition (s / r))
  have hμ : ContDiff ℝ ∞ μ :=
    contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.div_const r)))
  refine ⟨μ, hμ, ?_, ?_, ?_, ?_⟩
  · simpa [μ, Real.smoothTransition.zero] using hk
  · intro s
    exact mul_nonneg hk.le (sub_nonneg.mpr (Real.smoothTransition.le_one _))
  · intro s hs
    have hs' : 1 ≤ s / r := (one_le_div hr).mpr hs
    simp [μ, Real.smoothTransition.one_of_one_le hs']
  · intro s
    have hSm := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) (s / r)
    have hS := (hSm.hasDerivAt.comp s ((hasDerivAt_id s).div_const r))
    have hD : deriv μ s = -(k * (deriv Real.smoothTransition (s / r) / r)) := by
      have he := ((hS.const_sub 1).const_mul k).deriv
      change _ = _ at he
      have hFormula : deriv μ s = k * -(deriv Real.smoothTransition (s / r) * (1 / r)) := he
      rw [hFormula]
      ring
    have hD₀ : 0 ≤ deriv Real.smoothTransition (s / r) := Real.smoothTransition.monotone.deriv_nonneg
    have hSmall : k * (deriv Real.smoothTransition (s / r) / r) < 1 := by
      calc
        _ ≤ k * (B / r) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hDer _) hr.le) hk.le
        _ = B / (2 * (B + 1)) := by
          dsimp [k]
          field_simp
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [hD]
    exact ⟨by linarith, neg_nonpos.mpr (mul_nonneg hk.le (div_nonneg hD₀ hr.le))⟩

end

end Uniruledness.AbelianCover

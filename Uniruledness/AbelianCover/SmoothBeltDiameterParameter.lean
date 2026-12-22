import Uniruledness.AbelianCover.SmoothLoweringMorseHeight

/-! The diameter parametrization matches the distinct
linear speeds at the two ends of the return arc. -/

namespace Uniruledness.AbelianCover

open scoped ContDiff

set_option maxHeartbeats 3200000 in
/-- The central diameter can be traversed smoothly and
strictly monotonically, with the desired affine end germs. -/
theorem exists_smooth_belt_diameter_parameter {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ StrictMono θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t ≤ 3 / 32, θ t = 4 * r * (t - 1 / 8)) ∧
      (∀ t ≥ 5 / 32, θ t = 2 * r * (t - 1 / 8)) := by
  obtain ⟨ψ, hψ, hL, hR, hD⟩ := exists_smooth_positive_part_with_affine_ends
    (show 0 < (1 / 32 : ℝ) by norm_num)
  let θ (t : ℝ) := 4 * r * (t - 1 / 8) - 2 * r * ψ (t - 1 / 8)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.mul (contDiff_id.sub contDiff_const)).sub
    (contDiff_const.mul (hψ.comp (contDiff_id.sub contDiff_const)))
  have hPos (t : ℝ) : 0 < deriv θ t := by
    have hAffine : HasDerivAt (fun s : ℝ => s - 1 / 8) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).sub_const (1 / 8)
    have hψAt : HasDerivAt ψ (deriv ψ (t - 1 / 8)) (t - 1 / 8) :=
      (hψ.differentiable (by simp) (t - 1 / 8)).hasDerivAt
    have hp := ((hψAt.comp t hAffine).const_mul (2 * r))
    have h := (hAffine.const_mul (4 * r)).sub hp
    have hDer := h.deriv
    change deriv θ t = 4 * r * 1 - 2 * r * (deriv ψ (t - 1 / 8) * 1) at hDer
    rw [hDer, mul_one, mul_one]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (hD (t - 1 / 8)).2)]
  refine ⟨θ, hθ, strictMono_of_deriv_pos hPos, hPos, ?_, ?_⟩
  · intro t ht
    change 4 * r * (t - 1 / 8) - 2 * r * ψ (t - 1 / 8) = _
    rw [hL (t - 1 / 8) (by linarith), mul_zero, sub_zero]
  · intro t ht
    rw [show θ t = 4 * r * (t - 1 / 8) - 2 * r * (t - 1 / 8) from
      congrArg (fun z => 4 * r * (t - 1 / 8) - 2 * r * z) (hR _ (by linarith))]
    ring

end Uniruledness.AbelianCover

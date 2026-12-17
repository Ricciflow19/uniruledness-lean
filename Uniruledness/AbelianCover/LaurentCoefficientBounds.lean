import Uniruledness.AbelianCover.AnnularLaurentExpansion

/-!
# Bounds and changing radii for Laurent coefficients
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bound on a circle controls every Laurent coefficient,
including the coefficients of negative powers. -/
theorem annularLaurentCoefficient_norm_le {f : ℂ → E} {r M : ℝ}
    (hr : 0 < r) (hM : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ M) (n : ℤ) :
    ‖annularLaurentCoefficient f r n‖ ≤ M * r ^ (-n) := by
  have hFactor : ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    simp [norm_mul, abs_of_pos Real.pi_pos]
  have hBound (z : ℂ) (hz : z ∈ sphere 0 r) :
      ‖z ^ (-n - 1) • f z‖ ≤ r ^ (-n - 1) * M := by
    have hzR : ‖z‖ = r := by simpa only [sub_zero] using mem_sphere_iff_norm.mp hz
    rw [norm_smul, Complex.norm_zpow, hzR]
    exact mul_le_mul_of_nonneg_left (hM z hz) (zpow_nonneg hr.le _)
  have hC : r * r ^ (-n - 1) = r ^ (-n) := by
    nth_rw 1 [← zpow_one r]
    rw [← zpow_add₀ hr.ne']
    congr 1
    omega
  rw [annularLaurentCoefficient, norm_smul, hFactor]
  calc
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (r ^ (-n - 1) * M)) :=
      mul_le_mul_of_nonneg_left (circleIntegral.norm_integral_le_of_norm_le_const hr.le hBound)
        (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = r * r ^ (-n - 1) * M := by field_simp [Real.pi_ne_zero]
    _ = M * r ^ (-n) := by rw [hC, mul_comm]

/-- The Laurent coefficients of a holomorphic function on the
punctured plane are independent of the positive radius. -/
theorem puncturedLaurentCoefficient_eq {f : ℂ → E} (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (n : ℤ) :
    annularLaurentCoefficient f r n = annularLaurentCoefficient f R n := by
  rcases le_total r R with h | h
  · symm
    exact annularLaurentCoefficient_eq_of_differentiable hr h
      (fun z hz => hf z (fun he => hz.2 (he ▸ mem_ball_self hr))) n
  · exact annularLaurentCoefficient_eq_of_differentiable hR h
      (fun z hz => hf z (fun he => hz.2 (he ▸ mem_ball_self hR))) n

end

end Uniruledness.AbelianCover

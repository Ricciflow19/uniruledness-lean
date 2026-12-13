import Uniruledness.AbelianCover.PuncturedLaurentSplitting

/-!
# Laurent projections as contour integrals
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem punctured_circleIntegrable {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) {r : ℝ} (hr : 0 < r) :
    CircleIntegrable f 0 r := by
  apply ContinuousOn.circleIntegrable hr.le
  intro z hz
  have hz₀ : z ≠ 0 := by
    rintro rfl
    have he : (0 : ℝ) = r := by simpa using hz
    exact hr.ne' he.symm
  exact (hf z hz₀).continuousAt.continuousWithinAt

/-- On a disk strictly inside an outer circle, the nonnegative Laurent
part is the Cauchy transform of the original function along that circle. -/
theorem puncturedLaurentPositive_eq_circleIntegral {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z)
    {R : ℝ} {w : ℂ} (hw : ‖w‖ < R) :
    puncturedLaurentPositive f w =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, R), (z - w)⁻¹ • f z := by
  have hR := (norm_nonneg w).trans_lt hw
  unfold puncturedLaurentPositive
  simp_rw [puncturedLaurentCoefficient_eq hf zero_lt_one hR]
  exact (annularLaurent_positive_hasSum (punctured_circleIntegrable hf hR) hw).tsum_eq

/-- In the inverse coordinate, the negative Laurent part is represented
by a contour kernel that is holomorphic also at the origin. -/
theorem puncturedLaurentNegative_eq_circleIntegral {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z)
    {r : ℝ} (hr : 0 < r) {v : ℂ} (hv : r * ‖v‖ < 1) :
    puncturedLaurentNegative f v =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), (-(v * (z * v - 1)⁻¹)) • f z := by
  by_cases hv₀ : v = 0
  · subst v
    simp [puncturedLaurentNegative, circleIntegral]
  have hNorm := norm_pos_iff.mpr hv₀
  have hRad : r < ‖v⁻¹‖ := by
    rw [norm_inv, ← one_div, lt_div_iff₀ hNorm]
    exact hv
  have hInt := (annularLaurent_negative_hasSum hr (punctured_circleIntegrable hf hr) hRad).tsum_eq
  have hKernel (z : ℂ) : v * (z * v - 1)⁻¹ = (z - v⁻¹)⁻¹ := by
    rw [show z * v - 1 = (z - v⁻¹) * v by rw [sub_mul, inv_mul_cancel₀ hv₀],
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hv₀, one_mul]
  unfold puncturedLaurentNegative
  simp_rw [puncturedLaurentCoefficient_eq hf zero_lt_one hr]
  simp only [inv_inv] at hInt
  rw [hInt]
  have hIntegrand (z : ℂ) :
      (-(v * (z * v - 1)⁻¹)) • f z = (-1 : ℂ) • ((z - v⁻¹)⁻¹ • f z) := by
    rw [hKernel, neg_smul, neg_one_smul]
  simp_rw [hIntegrand, circleIntegral.integral_smul, neg_one_smul, smul_neg]

end

end Uniruledness.AbelianCover

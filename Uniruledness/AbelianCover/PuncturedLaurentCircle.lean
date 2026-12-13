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

omit [CompleteSpace E] in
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

set_option maxHeartbeats 4650000 in
/-- The Laurent expansion is a single summable series indexed by all
integer powers of the nonzero complex coordinate. -/
theorem puncturedLaurent_hasSum {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) {w : ℂ} (hw : w ≠ 0) :
    HasSum (fun n : ℤ => w ^ n • annularLaurentCoefficient f 1 n) (f w) := by
  have hNorm := norm_pos_iff.mpr hw
  let r := ‖w‖ / 2
  let R := ‖w‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hrw : r < ‖w‖ := by dsimp [r]; linarith
  have hwR : ‖w‖ < R := by dsimp [R]; linarith
  have hp0 := (annularLaurent_positive_hasSum (punctured_circleIntegrable hf hR) hwR).summable
  have hn0 := (annularLaurent_negative_hasSum hr (punctured_circleIntegrable hf hr) hrw).summable
  have hp : HasSum (fun n : ℕ => w ^ ((n : ℕ) : ℤ) • annularLaurentCoefficient f 1 (n : ℤ))
      (puncturedLaurentPositive f w) := by
    simpa only [zpow_natCast, puncturedLaurentPositive, puncturedLaurentCoefficient_eq hf hR zero_lt_one]
      using hp0.hasSum
  have hn : HasSum (fun n : ℕ => w ^ (-((n : ℤ) + 1)) • annularLaurentCoefficient f 1 (-((n : ℤ) + 1)))
      (puncturedLaurentNegative f w⁻¹) := by
    have hExp (n : ℕ) : w ^ (-((n : ℤ) + 1)) = w⁻¹ ^ (n + 1) := by
      rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg,
        zpow_natCast, ← inv_pow]
    simpa only [hExp, puncturedLaurentNegative, puncturedLaurentCoefficient_eq hf hr zero_lt_one]
      using hn0.hasSum
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ => w ^ n • annularLaurentCoefficient f 1 n) hp hn
  rwa [puncturedLaurentSplitting hf hw] at h

end

end Uniruledness.AbelianCover

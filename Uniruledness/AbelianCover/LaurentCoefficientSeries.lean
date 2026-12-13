import Uniruledness.AbelianCover.LaurentCoefficientBounds

/-!
# Integrating a normally convergent Laurent series
-/

namespace Uniruledness.AbelianCover

open Complex Filter MeasureTheory Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 6300000 in
/-- Extraction of a Cauchy Laurent coefficient commutes with a series
whose terms have a summable norm bound on the contour. -/
theorem annularLaurentCoefficient_hasSum_of_uniform_bound
    {ι : Type*} [Countable ι] {F : ι → ℂ → E} {u : ι → ℝ} (hu : Summable u)
    {r : ℝ} (hr : 0 < r) (m : ℤ)
    (hF : ∀ i, ContinuousOn (F i) (sphere 0 r))
    (hBound : ∀ i z, z ∈ sphere (0 : ℂ) r → ‖F i z‖ ≤ u i) :
    HasSum (fun i => annularLaurentCoefficient (F i) r m)
      (annularLaurentCoefficient (fun z => ∑' i, F i z) r m) := by
  let γ := circleMap (0 : ℂ) r
  let c : ℂ := 2 * Real.pi * I
  let k (θ : ℝ) := deriv γ θ * (γ θ) ^ (-m - 1)
  let G (i : ι) (θ : ℝ) := k θ • F i (γ θ)
  let U (i : ι) := r * r ^ (-m - 1) * u i
  have hγ (θ : ℝ) : γ θ ∈ sphere 0 r := circleMap_mem_sphere _ hr.le θ
  have hkNorm (θ : ℝ) : ‖k θ‖ = r * r ^ (-m - 1) := by
    simp [k, γ, deriv_circleMap, norm_zpow, norm_circleMap_zero, abs_of_pos hr]
  have hG (i : ι) :
      CircleIntegrable (fun z => z ^ (-m - 1) • F i z) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    have hPow : ContinuousOn (fun z : ℂ => z ^ (-m - 1)) (sphere 0 r) := by
      intro z hz
      have hZ : z ≠ 0 := by
        rintro rfl
        have he : (0 : ℝ) = r := by simpa using hz
        exact hr.ne' he.symm
      exact (hasDerivAt_zpow _ z (Or.inl hZ)).continuousAt.continuousWithinAt
    exact hPow.smul (hF i)
  have hInt : HasSum (fun i => ∫ θ in 0..2 * Real.pi, G i θ)
      (∫ θ in 0..2 * Real.pi, k θ • (∑' i, F i (γ θ))) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => U i)
    · intro i
      simpa only [G, k, γ, mul_smul, uIoc_of_le Real.two_pi_pos.le] using ((hG i).out.1.aestronglyMeasurable)
    · intro i
      exact Eventually.of_forall fun θ _ => by
        change ‖k θ • F i (γ θ)‖ ≤ U i
        rw [norm_smul, hkNorm]
        exact mul_le_mul_of_nonneg_left (hBound i _ (hγ θ))
          (mul_nonneg hr.le (zpow_nonneg hr.le _))
    · exact Eventually.of_forall fun _ _ => hu.mul_left _
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun θ _ =>
        (Summable.of_norm_bounded hu (fun i => hBound i _ (hγ θ))).hasSum.const_smul _
  simpa only [annularLaurentCoefficient, circleIntegral, G, k, γ, mul_smul, c, Pi.smul_apply] using
    hInt.const_smul c⁻¹

set_option maxHeartbeats 4800000 in
/-- Cauchy extraction picks the indicated coefficient of a Laurent monomial. -/
theorem annularLaurentCoefficient_monomial (v : E) {r : ℝ} (hr : 0 < r) (n m : ℤ) :
    annularLaurentCoefficient (fun z : ℂ => z ^ n • v) r m = if n = m then v else 0 := by
  have hInt : (∮ z in C((0 : ℂ), r), z ^ (-m - 1) • (z ^ n • v)) =
      (∮ z in C((0 : ℂ), r), z ^ (n - m - 1)) • v := by
    rw [← circleIntegral.integral_smul_const]
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hZ : z ≠ 0 := by
      rintro rfl
      have he : (0 : ℝ) = r := by simpa using hz
      exact hr.ne' he.symm
    change z ^ (-m - 1) • (z ^ n • v) = z ^ (n - m - 1) • v
    rw [smul_smul, ← zpow_add₀ hZ, show -m - 1 + n = n - m - 1 by omega]
  unfold annularLaurentCoefficient
  rw [hInt]
  split_ifs with h
  · subst m
    have h0 : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
    have hC : (∮ z in C((0 : ℂ), r), z ^ (-1 : ℤ)) = (2 * Real.pi * I : ℂ) := by
      simpa only [sub_zero, zpow_neg_one] using circleIntegral.integral_sub_inv_of_mem_ball h0
    rw [sub_self, zero_sub, hC, inv_smul_smul₀]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  · have hh : n - m - 1 ≠ -1 := by omega
    have hC : (∮ z in C((0 : ℂ), r), z ^ (n - m - 1)) = 0 := by
      simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hh 0 0 r
    rw [hC, zero_smul, smul_zero]

end

end Uniruledness.AbelianCover

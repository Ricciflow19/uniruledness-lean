import Uniruledness.AbelianCover.AnnularCauchyLaurentCoefficients

/-!
# Summation of positive and negative Laurent parts on an annulus
-/

namespace Uniruledness.AbelianCover

open Complex Filter MeasureTheory Metric Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- The positive Laurent part is given by the outer Cauchy integral. -/
theorem annularLaurent_positive_hasSum {f : ℂ → E} {R : ℝ} {w : ℂ}
    (hf : CircleIntegrable f 0 R) (hw : ‖w‖ < R) :
    HasSum (fun n : ℕ => w ^ n • annularLaurentCoefficient f R (n : ℤ))
      ((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, R), (z - w)⁻¹ • f z) := by
  have h := hasSum_cauchyPowerSeries_integral hf hw
  rw [zero_add] at h
  convert h using 1
  funext n
  have hExp (z : ℂ) : z ^ (-(n : ℤ) - 1) = z⁻¹ ^ n * z⁻¹ := by
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega,
      zpow_neg, zpow_natCast, ← inv_pow, pow_succ]
  simp only [annularLaurentCoefficient, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Fin.prod_const, sub_zero, hExp, mul_smul]

set_option maxHeartbeats 4800000 in
private theorem annularLaurent_innerGeometric_hasSum {f : ℂ → E} {r : ℝ} {w : ℂ}
    (hr : 0 < r) (hf : CircleIntegrable f 0 r) (hw : r < ‖w‖) :
    HasSum (fun n : ℕ => ∮ z in C(0, r), (z / w) ^ n • w⁻¹ • f z)
      (∮ z in C(0, r), (w - z)⁻¹ • f z) := by
  let q := r / ‖w‖
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hr.trans hw)
  have hq₀ : 0 ≤ q := div_nonneg hr.le (norm_nonneg w)
  have hq₁ : q < 1 := (div_lt_one (hr.trans hw)).mpr hw
  have hZ (θ : ℝ) : ‖circleMap 0 r θ / w‖ = q := by
    rw [norm_div, norm_circleMap_zero, abs_of_pos hr]
  have hDeriv (θ : ℝ) : ‖deriv (circleMap 0 r) θ‖ = r := by
    rw [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hr, norm_I, mul_one]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n θ => ‖f (circleMap 0 r θ)‖ * (q ^ n * q)) (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
  · simp only [deriv_circleMap]
    apply_rules [AEStronglyMeasurable.smul, hf.def'.1] <;> apply Measurable.aestronglyMeasurable <;> fun_prop
  · filter_upwards with θ _
    simp only [norm_smul, hDeriv, norm_pow, hZ, norm_inv]
    dsimp [q]
    rw [div_eq_mul_inv]
    exact le_of_eq (by ring)
  · exact Eventually.of_forall fun θ _ =>
      ((summable_geometric_of_lt_one hq₀ hq₁).mul_right q).mul_left ‖f (circleMap 0 r θ)‖
  · simpa only [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one hq₀ hq₁] using
      hf.norm.mul_continuousOn (continuousOn_const (c := (1 - q)⁻¹ * q))
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    let z := circleMap (0 : ℂ) r θ
    have hz : ‖z / w‖ < 1 := by
      simpa only [z, norm_div, norm_circleMap_zero, abs_of_pos hr, q] using hq₁
    have hK : (1 - z / w)⁻¹ * w⁻¹ = (w - z)⁻¹ := by
      rw [← mul_inv, sub_mul, one_mul, div_mul_cancel₀ _ hw₀]
    have h := (hasSum_geometric_of_norm_lt_one hz).smul_const (w⁻¹ • f z)
    simpa only [smul_smul, hK] using h

set_option maxHeartbeats 4400000 in
/-- The negative Laurent part is given by the negative of the inner
Cauchy integral. -/
theorem annularLaurent_negative_hasSum {f : ℂ → E} {r : ℝ} {w : ℂ}
    (hr : 0 < r) (hf : CircleIntegrable f 0 r) (hw : r < ‖w‖) :
    HasSum (fun n : ℕ => w⁻¹ ^ (n + 1) • annularLaurentCoefficient f r (-((n : ℤ) + 1)))
      (-((2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), (z - w)⁻¹ • f z)) := by
  have h := (annularLaurent_innerGeometric_hasSum hr hf hw).const_smul (2 * Real.pi * I : ℂ)⁻¹
  have hNeg : (∮ z in C(0, r), (w - z)⁻¹ • f z) =
      -(∮ z in C(0, r), (z - w)⁻¹ • f z) := by
    have hEq (z : ℂ) : (w - z)⁻¹ • f z = (-1 : ℂ) • ((z - w)⁻¹ • f z) := by
      rw [← neg_sub z w, inv_neg, neg_smul, neg_one_smul]
    simp_rw [hEq, circleIntegral.integral_smul, neg_one_smul]
  rw [hNeg, smul_neg] at h
  have hTerm (n : ℕ) :
      (∮ z in C(0, r), (z / w) ^ n • w⁻¹ • f z) =
        w⁻¹ ^ (n + 1) • ∮ z in C(0, r), z ^ n • f z := by
    rw [← circleIntegral.integral_smul]
    apply circleIntegral.integral_congr hr.le
    intro z _
    simp only [div_eq_mul_inv, mul_pow, pow_succ, ← mul_smul]
    congr 1
    ring
  convert h using 1
  funext n
  have hExp (z : ℂ) : z ^ (-(-((n : ℤ) + 1)) - 1) = z ^ n := by
    rw [neg_neg, add_sub_cancel_right, zpow_natCast]
  simp only [hTerm, annularLaurentCoefficient, hExp]
  exact smul_comm _ _ _

/-- A holomorphic function on an annulus equals the sum of its
convergent nonnegative and negative Laurent parts. -/
theorem annularLaurentExpansion {f : ℂ → E} {r R : ℝ} {w : ℂ}
    (hr : 0 < r) (hw₁ : r < ‖w‖) (hw₂ : ‖w‖ < R)
    (hf : ∀ z ∈ closedBall 0 R \ ball 0 r, DifferentiableAt ℂ f z) :
    (∑' n : ℕ, w ^ n • annularLaurentCoefficient f R (n : ℤ)) +
      (∑' n : ℕ, w⁻¹ ^ (n + 1) • annularLaurentCoefficient f r (-((n : ℤ) + 1))) = f w := by
  have hrR := hw₁.trans hw₂
  have hInt (t : ℝ) (ht₁ : r ≤ t) (ht₂ : t ≤ R) : CircleIntegrable f 0 t := by
    have hCont : ContinuousOn f (sphere 0 t) := by
      intro z hz
      have hNorm : ‖z‖ = t := by simpa only [sub_zero] using mem_sphere_iff_norm.mp hz
      have hIn : z ∈ closedBall 0 R \ ball 0 r := by
        simp only [Set.mem_sdiff, mem_ball_iff_norm, mem_closedBall_iff_norm, sub_zero, hNorm, not_lt]
        exact ⟨ht₂, ht₁⟩
      exact (hf z hIn).continuousAt.continuousWithinAt
    exact hCont.circleIntegrable (hr.le.trans ht₁)
  rw [(annularLaurent_positive_hasSum (hInt R hrR.le le_rfl) hw₂).tsum_eq,
    (annularLaurent_negative_hasSum hr (hInt r le_rfl hrR.le) hw₁).tsum_eq,
    ← sub_eq_add_neg, ← smul_sub]
  rw [annularCauchyIntegral_formula hr (by simpa only [dist_zero_right] using hw₁)
    (by simpa only [mem_ball_iff_norm, sub_zero] using hw₂) hf]
  exact inv_smul_smul₀ (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) _

end

end Uniruledness.AbelianCover

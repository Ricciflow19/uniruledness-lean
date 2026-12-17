import Uniruledness.AbelianCover.LaurentCoefficientBounds

/-!
# Entire positive and negative Laurent parts
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set
open scoped ENNReal NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem punctured_circle_norm_bound {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M := by
  have hcont : ContinuousOn (fun z => ‖f z‖) (sphere (0 : ℂ) r) := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      have he : (0 : ℝ) = r := by simpa using hz
      exact hr.ne' he.symm
    exact (hf z hz₀).continuousAt.norm.continuousWithinAt
  obtain ⟨b, hb⟩ := (isCompact_sphere (0 : ℂ) r).bddAbove_image hcont
  exact ⟨max 0 b, le_max_left _ _, fun z hz => (hb ⟨z, hz, rfl⟩).trans (le_max_right _ _)⟩

private def laurentPowerSeries (a : ℕ → E) : FormalMultilinearSeries ℂ ℂ E :=
  fun n => ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (a n)

private theorem laurentPowerSeries_radius_le (a : ℕ → E) {r : ℝ≥0} {M : ℝ}
    (h : ∀ n, ‖a n‖ * (r : ℝ) ^ n ≤ M) :
    (r : ℝ≥0∞) ≤ (laurentPowerSeries a).radius :=
  (laurentPowerSeries a).le_radius_of_bound M fun n => by
    simpa only [laurentPowerSeries, ContinuousMultilinearMap.norm_mkPiRing] using h n

private def negativeLaurentPowerCoefficient (f : ℂ → E) : ℕ → E
  | 0 => 0
  | n + 1 => annularLaurentCoefficient f 1 (-((n : ℤ) + 1))

/-- The nonnegative Laurent powers of a punctured-plane holomorphic
function, evaluated at a point of the plane. -/
def puncturedLaurentPositive (f : ℂ → E) (w : ℂ) : E :=
  ∑' n : ℕ, w ^ n • annularLaurentCoefficient f 1 (n : ℤ)

/-- The negative Laurent powers, evaluated in the inverse coordinate
and extended to zero. -/
def puncturedLaurentNegative (f : ℂ → E) (v : ℂ) : E :=
  ∑' n : ℕ, v ^ (n + 1) • annularLaurentCoefficient f 1 (-((n : ℤ) + 1))

variable [CompleteSpace E]

private theorem laurentPowerSeries_analyticAt (a : ℕ → E)
    (h : ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) ≤ (laurentPowerSeries a).radius)
    (z : ℂ) : AnalyticAt ℂ (laurentPowerSeries a).sum z := by
  let r : ℝ≥0 := ‖z‖₊ + 1
  have hr : 0 < r := by positivity
  have hRadius := h r hr
  have hpos : 0 < (laurentPowerSeries a).radius := (ENNReal.coe_pos.mpr hr).trans_le hRadius
  apply ((laurentPowerSeries a).hasFPowerSeriesOnBall hpos).analyticOnNhd
  rw [mem_eball_zero_iff]
  refine lt_of_lt_of_le (b := (r : ℝ≥0∞)) ?_ hRadius
  change (‖z‖₊ : ℝ≥0∞) < (r : ℝ≥0∞)
  rw [ENNReal.coe_lt_coe]
  exact lt_add_of_pos_right _ zero_lt_one

private theorem laurentPowerSeries_summable (a : ℕ → E)
    (h : ∀ r : ℝ≥0, 0 < r → (r : ℝ≥0∞) ≤ (laurentPowerSeries a).radius)
    (z : ℂ) : Summable (fun n : ℕ => z ^ n • a n) := by
  let r : ℝ≥0 := ‖z‖₊ + 1
  have hr : 0 < r := by positivity
  have hz : z ∈ eball (0 : ℂ) (laurentPowerSeries a).radius := by
    rw [mem_eball_zero_iff]
    refine lt_of_lt_of_le (b := (r : ℝ≥0∞)) ?_ (h r hr)
    change (‖z‖₊ : ℝ≥0∞) < (r : ℝ≥0∞)
    rw [ENNReal.coe_lt_coe]
    exact lt_add_of_pos_right _ zero_lt_one
  simpa only [laurentPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
    Fintype.card_fin] using ((laurentPowerSeries a).hasSum hz).summable

/-- The nonnegative Laurent part of a holomorphic function on the
punctured plane is entire. -/
theorem puncturedLaurentPositive_analyticAt {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) (z : ℂ) :
    AnalyticAt ℂ (puncturedLaurentPositive f) z := by
  let a (n : ℕ) := annularLaurentCoefficient f 1 (n : ℤ)
  have h (r : ℝ≥0) (hr : 0 < r) :
      (r : ℝ≥0∞) ≤ (laurentPowerSeries a).radius := by
    have hr' : 0 < (r : ℝ) := hr
    obtain ⟨M, _, hM⟩ := punctured_circle_norm_bound hf hr'
    apply laurentPowerSeries_radius_le a
    intro n
    have hC := annularLaurentCoefficient_norm_le hr' hM (n : ℤ)
    rw [← puncturedLaurentCoefficient_eq hf zero_lt_one hr', zpow_neg, zpow_natCast] at hC
    have hpow := pow_pos hr' n
    exact (le_div_iff₀ hpow).mp (by simpa only [a, div_eq_mul_inv] using hC)
  have hEq : (laurentPowerSeries a).sum = puncturedLaurentPositive f := by
    funext w
    simp only [FormalMultilinearSeries.sum, laurentPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
      Fin.prod_const, a, puncturedLaurentPositive]
  rw [← hEq]
  exact laurentPowerSeries_analyticAt a h z

/-- The negative Laurent part is entire in the inverse coordinate. -/
theorem puncturedLaurentNegative_analyticAt {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) (z : ℂ) :
    AnalyticAt ℂ (puncturedLaurentNegative f) z := by
  let a := negativeLaurentPowerCoefficient f
  have h (r : ℝ≥0) (hr : 0 < r) :
      (r : ℝ≥0∞) ≤ (laurentPowerSeries a).radius := by
    have hr' : 0 < (r : ℝ) := hr
    have hi : 0 < (r : ℝ)⁻¹ := inv_pos.mpr hr'
    obtain ⟨M, hM₀, hM⟩ := punctured_circle_norm_bound hf hi
    apply laurentPowerSeries_radius_le a
    rintro (_ | n)
    · simpa [a, negativeLaurentPowerCoefficient] using hM₀
    · have hC := annularLaurentCoefficient_norm_le hi hM (-((n : ℤ) + 1))
      rw [← puncturedLaurentCoefficient_eq hf zero_lt_one hi, neg_neg,
        show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast, inv_pow] at hC
      exact (le_div_iff₀ (pow_pos hr' (n + 1))).mp
        (by simpa only [a, negativeLaurentPowerCoefficient, div_eq_mul_inv, Nat.cast_add,
          Nat.cast_one] using hC)
  have hEq : (laurentPowerSeries a).sum = puncturedLaurentNegative f := by
    funext w
    simp only [FormalMultilinearSeries.sum, laurentPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
      Fin.prod_const]
    rw [(laurentPowerSeries_summable a h w).tsum_eq_zero_add]
    simp [a, negativeLaurentPowerCoefficient, puncturedLaurentNegative]
  rw [← hEq]
  exact laurentPowerSeries_analyticAt a h z

/-- A holomorphic function on the punctured plane splits into an entire
function of the original coordinate and one of the inverse coordinate. -/
theorem puncturedLaurentSplitting {f : ℂ → E}
    (hf : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z) {w : ℂ} (hw : w ≠ 0) :
    puncturedLaurentPositive f w + puncturedLaurentNegative f w⁻¹ = f w := by
  have ht := norm_pos_iff.mpr hw
  let r := ‖w‖ / 2
  let R := 2 * ‖w‖
  have hr : 0 < r := by dsimp [r]; positivity
  have h₁ : r < ‖w‖ := by dsimp [r]; linarith
  have h₂ : ‖w‖ < R := by dsimp [R]; linarith
  have hR := ht.trans h₂
  have hA : ∀ z ∈ closedBall (0 : ℂ) R \ ball 0 r, DifferentiableAt ℂ f z :=
    fun z hz => hf z (fun he => hz.2 (he ▸ mem_ball_self hr))
  unfold puncturedLaurentPositive puncturedLaurentNegative
  have hPos (n : ℕ) := puncturedLaurentCoefficient_eq hf zero_lt_one hR (n : ℤ)
  have hNeg (n : ℕ) := puncturedLaurentCoefficient_eq hf zero_lt_one hr (-((n : ℤ) + 1))
  simp only [hPos, hNeg]
  exact annularLaurentExpansion hr h₁ h₂ hA

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuous cube roots along a complex line segment
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped unitInterval

noncomputable section

private def signedCubeRoot (x : ℝ) : ℝ :=
  (max x 0) ^ (1 / 3 : ℝ) - (max (-x) 0) ^ (1 / 3 : ℝ)

private theorem signedCubeRoot_continuous : Continuous signedCubeRoot := by
  exact ((Real.continuous_rpow_const (by positivity : 0 ≤ (1 / 3 : ℝ))).comp
    (continuous_id.max continuous_const)).sub
      ((Real.continuous_rpow_const (by positivity : 0 ≤ (1 / 3 : ℝ))).comp
        (continuous_id.neg.max continuous_const))

theorem real_cubicRoot_pow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem signedCubeRoot_pow (x : ℝ) : signedCubeRoot x ^ (3 : ℕ) = x := by
  have hExp : (1 / 3 : ℝ) ≠ 0 := by norm_num
  by_cases hx : 0 ≤ x
  · rw [signedCubeRoot, max_eq_left hx, max_eq_right (by linarith : -x ≤ 0), Real.zero_rpow hExp, sub_zero]
    exact real_cubicRoot_pow x hx
  · rw [signedCubeRoot, max_eq_right (le_of_not_ge hx), max_eq_left (by linarith : 0 ≤ -x),
      Real.zero_rpow hExp, zero_sub, neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num,
      real_cubicRoot_pow (-x) (by linarith), neg_one_mul, neg_neg]

private theorem signedCubeRoot_one : signedCubeRoot 1 = 1 := by
  have hExp : (1 / 3 : ℝ) ≠ 0 := by norm_num
  norm_num [signedCubeRoot, Real.zero_rpow hExp]

private theorem complex_cubicRoot_pow (z : ℂ) : (z ^ (1 / 3 : ℂ)) ^ (3 : ℕ) = z := by
  rw [← Complex.cpow_mul_nat]
  norm_num

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The segment from a cube to any complex point admits a continuous
cube root with the prescribed starting value. -/
theorem exists_continuousCubeRoot_segment (u b : ℂ) :
    ∃ r : I → ℂ, Continuous r ∧ r 0 = u ∧ ∀ t : I,
      r t ^ 3 = (1 - (t : ℝ) : ℝ) * u ^ 3 + (t : ℝ) * b := by
  let e : ℂ := 1 / 3
  by_cases hu : u = 0
  · let r (t : I) := ((t : ℝ) ^ (1 / 3 : ℝ) : ℝ) * b ^ e
    have hC : Continuous r := (Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const (by positivity : 0 ≤ (1 / 3 : ℝ))).comp
        continuous_subtype_val)).mul continuous_const
    refine ⟨r, hC, ?_, fun t => ?_⟩
    · simp [r, hu]
    · simp only [r, mul_pow, ← Complex.ofReal_pow, real_cubicRoot_pow _ t.property.1, e,
        complex_cubicRoot_pow, hu, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, zero_add]
  · let w := b / u ^ 3
    let z (t : I) : ℂ := (1 - (t : ℝ) : ℝ) + (t : ℝ) * w
    have hc : Continuous z :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
    have hz₀ : z 0 = 1 := by simp [z]
    have hz (t : I) : u ^ 3 * z t = (1 - (t : ℝ) : ℝ) * u ^ 3 + (t : ℝ) * b := by
      change u ^ 3 * (↑(1 - (t : ℝ)) + (t : ℝ) * (b / u ^ 3)) = _
      field_simp [pow_ne_zero 3 hu]
    by_cases hS : w ∈ Complex.slitPlane
    · have hZ (t : I) : z t ∈ Complex.slitPlane := by
        by_cases ht : (t : ℝ) = 0
        · left
          simp [z, ht]
        · have ht' : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
          rcases hS with hR | hI
          · left
            change 0 < w.re at hR
            have h := mul_pos ht' hR
            simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
            linarith [t.property.2]
          · right
            change w.im ≠ 0 at hI
            simpa only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              zero_mul, add_zero, zero_add] using mul_ne_zero ht hI
      let r (t : I) := u * z t ^ e
      refine ⟨r, continuous_iff_continuousAt.mpr (fun t =>
        continuousAt_const.mul ((continuousAt_cpow_const (b := e) (hZ t)).comp hc.continuousAt)),
        ?_, fun t => ?_⟩
      · simp [r, hz₀]
      · rw [show r t ^ 3 = u ^ 3 * (z t ^ e) ^ 3 from mul_pow _ _ _]
        exact (congrArg (u ^ 3 * ·) (complex_cubicRoot_pow (z t))).trans (hz t)
    · have hI : w.im = 0 := by
        by_contra hw
        exact hS (Or.inr hw)
      let r (t : I) := u * (signedCubeRoot (z t).re : ℂ)
      have hR : Continuous r := continuous_const.mul
        (Complex.continuous_ofReal.comp (signedCubeRoot_continuous.comp (Complex.continuous_re.comp hc)))
      refine ⟨r, hR, by simp [r, hz₀, signedCubeRoot_one], fun t => ?_⟩
      have hzI : (z t).im = 0 := by simp [z, Complex.mul_im, hI]
      have hzR : ((z t).re : ℂ) = z t := by
        apply Complex.ext <;> simp [hzI]
      change (u * (signedCubeRoot (z t).re : ℂ)) ^ 3 = _
      rw [mul_pow, ← Complex.ofReal_pow, signedCubeRoot_pow, hzR]
      exact hz t

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.Basic

/-!
# Moving a finite collection of complex punctures by a small homeomorphism
-/

namespace Uniruledness.AbelianCover

open Set
open scoped BigOperators NNReal

noncomputable section

private def punctureBump (R : ℝ≥0) (c z : ℂ) : ℝ := max 0 (1 - dist z c / R)

private theorem punctureBump_lipschitz (R : ℝ≥0) (hR : 0 < R) (c : ℂ) :
    LipschitzWith (R⁻¹) (punctureBump R c) := by
  have hR' : 0 < (R : ℝ) := hR
  apply LipschitzWith.const_max
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_inv]
  have hc := (LipschitzWith.dist_left c).dist_le_mul y x
  rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] at hc
  calc
    |1 - dist x c / R - (1 - dist y c / R)| = |(dist y c - dist x c) / R| := by congr 1 <;> ring
    _ = |dist y c - dist x c| / R := by rw [abs_div, abs_of_pos hR']
    _ ≤ dist x y / R := div_le_div_of_nonneg_right hc hR'.le
    _ = (R : ℝ)⁻¹ * dist x y := by rw [div_eq_mul_inv, mul_comm]

private theorem punctureBump_center (R : ℝ≥0) (c : ℂ) : punctureBump R c c = 1 := by
  simp [punctureBump]

private theorem punctureBump_eq_zero {R : ℝ≥0} (hR : 0 < R) {c z : ℂ} (h : (R : ℝ) ≤ dist z c) :
    punctureBump R c z = 0 := by
  unfold punctureBump
  apply max_eq_left
  apply sub_nonpos.mpr
  exact (le_div_iff₀ (show 0 < (R : ℝ) from hR)).mpr (by simpa using h)

variable {ι : Type*} [Fintype ι]

/-- A weighted displacement whose summands are supported near the
original punctures. -/
def complexPunctureDisplacement (R : ℝ≥0) (c w : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, punctureBump R (c i) z • (w i - c i)

def complexPunctureMotionBound (R : ℝ≥0) (c w : ι → ℂ) : ℝ≥0 :=
  ∑ i, R⁻¹ * ‖w i - c i‖₊

set_option maxHeartbeats 13000000 in
private theorem complexPunctureDisplacement_lipschitz (R : ℝ≥0) (hR : 0 < R) (c w : ι → ℂ) :
    LipschitzWith (complexPunctureMotionBound R c w) (complexPunctureDisplacement R c w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, complexPunctureDisplacement, complexPunctureDisplacement,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖punctureBump R (c i) x • (w i - c i) - punctureBump R (c i) y • (w i - c i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ((R : ℝ)⁻¹ * ‖w i - c i‖) * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have h := (punctureBump_lipschitz R hR (c i)).dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_inv, dist_eq_norm] at h
      calc
        _ ≤ ((R : ℝ)⁻¹ * ‖x - y‖) * ‖w i - c i‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
        _ = _ := by ring
    _ = _ := by simp [complexPunctureMotionBound, Finset.sum_mul]

private def complexPunctureMotion (R : ℝ≥0) (c w : ι → ℂ) (z : ℂ) : ℂ :=
  z + complexPunctureDisplacement R c w z

set_option backward.isDefEq.respectTransparency false in
/-- A displacement with Lipschitz constant below one gives a global
homeomorphism of the complex plane. -/
def complexPunctureMotionHomeomorph (R : ℝ≥0) (hR : 0 < R) (c w : ι → ℂ)
    (hSmall : complexPunctureMotionBound R c w < 1) : ℂ ≃ₜ ℂ := by
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.refl ℝ ℂ
  have hApprox : ApproximatesLinearOn (complexPunctureMotion R c w)
      (e : ℂ →L[ℝ] ℂ) univ (complexPunctureMotionBound R c w) := by
    intro x _ y _
    change ‖(x + complexPunctureDisplacement R c w x) - (y + complexPunctureDisplacement R c w y) -
      (x - y)‖ ≤ _
    rw [show (x + complexPunctureDisplacement R c w x) - (y + complexPunctureDisplacement R c w y) -
      (x - y) = complexPunctureDisplacement R c w x - complexPunctureDisplacement R c w y by abel]
    simpa only [dist_eq_norm] using (complexPunctureDisplacement_lipschitz R hR c w).dist_le_mul x y
  exact hApprox.toHomeomorph (.inr (by simpa [e] using hSmall))

set_option backward.isDefEq.respectTransparency false in
/-- For separated original punctures, the homeomorphism sends each
puncture to its prescribed nearby position. -/
theorem complexPunctureMotionHomeomorph_center (R : ℝ≥0) (hR : 0 < R) (c w : ι → ℂ)
    (hSmall : complexPunctureMotionBound R c w < 1)
    (hSep : ∀ i j, i ≠ j → (R : ℝ) ≤ dist (c i) (c j)) (j : ι) :
    complexPunctureMotionHomeomorph R hR c w hSmall (c j) = w j := by
  classical
  change c j + (∑ i, punctureBump R (c i) (c j) • (w i - c i)) = w j
  rw [Finset.sum_eq_single j]
  · rw [punctureBump_center, one_smul]
    abel
  · intro i _ hi
    rw [punctureBump_eq_zero hR (hSep j i (Ne.symm hi)), zero_smul]
  · simp

end

end Uniruledness.AbelianCover

import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Positive area in an affine wall disk
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

/-- Integrate a real area density in the complex unit disk using polar coordinates. -/
def wallDiskArea (ρ : ℂ → ℝ) : ℝ :=
  ∫ r : ℝ in 0..1, r * ∫ t : ℝ in 0..2 * Real.pi, ρ (circleMap 0 r t)

/-- A continuous strictly positive area density has positive total
area on a normalized wall disk. -/
theorem wallDiskArea_pos {ρ : ℂ → ℝ} (hρ : Continuous ρ) (hPos : ∀ z, 0 < ρ z) :
    0 < wallDiskArea ρ := by
  let A (r : ℝ) := ∫ t : ℝ in 0..2 * Real.pi, ρ (circleMap 0 r t)
  have hA : Continuous A := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ _ _
    fun_prop
  have hI : Continuous (fun r : ℝ => r * A r) := continuous_id.mul hA
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (hI.intervalIntegrable 0 1) _ zero_lt_one
  intro r hr
  have hInner : Continuous (fun t : ℝ => ρ (circleMap 0 r t)) := by fun_prop
  have hInnerPos : 0 < A r := intervalIntegral.intervalIntegral_pos_of_pos
    (hInner.intervalIntegrable 0 (2 * Real.pi)) (fun t => hPos (circleMap 0 r t)) (by positivity)
  exact mul_pos hr.1 hInnerPos

end

end Uniruledness.AbelianCover

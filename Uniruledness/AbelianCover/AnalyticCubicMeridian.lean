import Mathlib.RingTheory.RootsOfUnity.Complex
import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates

/-!
# Meridian paths in the cubic normal form
-/

namespace Uniruledness.AbelianCover

open Complex

noncomputable section

private abbrev τ : ℂ := 2 * Real.pi * Complex.I

/-- A lift around a single cubic branch coordinate, measured in turns. -/
def cubicMeridianLift (u : ℂ) (t : ℝ) : ℂ :=
  u * Complex.exp (τ * (t : ℂ) / 3)

/-- The positive loop in the base traced by the cubic meridian lift. -/
def cubicMeridianLoop (u : ℂ) (t : ℝ) : ℂ :=
  u ^ 3 * Complex.exp (τ * (t : ℂ))

theorem cubicMeridianLift_continuous (u : ℂ) : Continuous (cubicMeridianLift u) := by
  unfold cubicMeridianLift
  fun_prop

theorem cubicMeridianLift_cube (u : ℂ) (t : ℝ) : cubicMeridianLift u t ^ 3 = cubicMeridianLoop u t := by
  rw [cubicMeridianLift, cubicMeridianLoop, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  norm_num <;> ring

theorem cubicMeridianLoop_end (u : ℂ) : cubicMeridianLoop u 1 = u ^ 3 := by
  simp [cubicMeridianLoop, τ, Complex.exp_two_pi_mul_I]

theorem cubicMeridianLift_start (u : ℂ) : cubicMeridianLift u 0 = u := by
  simp [cubicMeridianLift]

theorem cubicMeridianLift_end (u : ℂ) : cubicMeridianLift u 1 = u * Complex.exp (τ / 3) := by
  simp [cubicMeridianLift]

/-- A positive meridian at a nonzero point reaches a different root. -/
theorem cubicMeridianLift_end_ne_start {u : ℂ} (hu : u ≠ 0) : cubicMeridianLift u 1 ≠ cubicMeridianLift u 0 := by
  rw [cubicMeridianLift_end, cubicMeridianLift_start]
  intro h
  have hξ : IsPrimitiveRoot (Complex.exp (τ / 3)) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have he : Complex.exp (τ / 3) = 1 := mul_left_cancel₀ hu (h.trans (mul_one u).symm)
  have hPow : Complex.exp (τ / 3) ^ (1 : ℕ) = Complex.exp (τ / 3) ^ (0 : ℕ) := by simp [he]
  have hBad := hξ.pow_inj (by decide : (1 : ℕ) < 3) (by decide : (0 : ℕ) < 3) hPow
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

/-- In the mixed normal form a meridian in one ramified coordinate
projects to the corresponding loop and leaves the other coordinates fixed. -/
theorem mixedCubicBaseCoordinates_meridian (B : Finset I) (v : I → ℂ) (j : I)
    (hj : j ∈ B) (t : ℝ) :
    mixedCubicBaseCoordinates B (Function.update v j (cubicMeridianLift (v j) t)) =
      Function.update (mixedCubicBaseCoordinates B v) j (cubicMeridianLoop (v j) t) := by
  funext i
  by_cases h : i = j
  · subst i
    simp only [mixedCubicBaseCoordinates, Function.update_self, if_pos hj]
    exact cubicMeridianLift_cube (v j) t
  · simp [mixedCubicBaseCoordinates, Function.update_of_ne h]

end

end Uniruledness.AbelianCover

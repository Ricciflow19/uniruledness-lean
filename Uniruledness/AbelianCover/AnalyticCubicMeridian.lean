import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.RootsOfUnity.Complex
import Uniruledness.AbelianCover.AnalyticMixedCubicCoordinates

/-!
# Meridian paths in the cubic normal form
-/

namespace Uniruledness.AbelianCover

open Complex Set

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

/-- The lifted meridian keeps the modulus of the ramified coordinate fixed. -/
theorem cubicMeridianLift_norm (u : ℂ) (t : ℝ) : ‖cubicMeridianLift u t‖ = ‖u‖ := by
  have h : τ * (t : ℂ) / 3 = ((2 * Real.pi * t / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    unfold τ
    ring
  rw [cubicMeridianLift, h, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re]

theorem cubicMeridianLift_cube (u : ℂ) (t : ℝ) : cubicMeridianLift u t ^ 3 = cubicMeridianLoop u t := by
  rw [cubicMeridianLift, cubicMeridianLoop, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  norm_num <;> ring

/-- Adding an integral number of turns leaves the projected cubic path unchanged. -/
theorem cubicMeridianLift_cube_add_nat (u : ℂ) (t : ℝ) (k : ℕ) :
    cubicMeridianLift u (t + k) ^ 3 = cubicMeridianLift u t ^ 3 := by
  rw [cubicMeridianLift_cube, cubicMeridianLift_cube]
  have hK : Complex.exp (τ * (k : ℂ)) = 1 := by
    rw [mul_comm, Complex.exp_nat_mul]
    simp [τ, Complex.exp_two_pi_mul_I]
  unfold cubicMeridianLoop
  rw [Complex.ofReal_add, Complex.ofReal_natCast, mul_add, Complex.exp_add, hK, mul_one]

theorem cubicMeridianLoop_end (u : ℂ) : cubicMeridianLoop u 1 = u ^ 3 := by
  simp [cubicMeridianLoop, τ, Complex.exp_two_pi_mul_I]

theorem cubicMeridianLift_start (u : ℂ) : cubicMeridianLift u 0 = u := by
  simp [cubicMeridianLift]

theorem cubicMeridianLift_end (u : ℂ) : cubicMeridianLift u 1 = u * Complex.exp (τ / 3) := by
  simp [cubicMeridianLift]

theorem cubicMeridianLift_three (u : ℂ) : cubicMeridianLift u 3 = u := by
  rw [cubicMeridianLift, show τ * ((3 : ℝ) : ℂ) / 3 = τ by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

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

/-- In a product of disks centered on the branch coordinate hyperplane,
the lifted meridian stays inside the disks. -/
theorem cubicMeridianLift_stays_in_coordinate_disks (v a : I → ℂ) (r : I → ℝ) (j : I)
    (h₀ : a j = 0) (h : ∀ i, dist (v i) (a i) < r i) (t : ℝ) :
    ∀ i, dist (Function.update v j (cubicMeridianLift (v j) t) i) (a i) < r i := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [Function.update_self, h₀, dist_zero_right, cubicMeridianLift_norm] using h j
  · simpa only [Function.update_of_ne hi] using h i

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

/-- Three turns in the base lift to a loop in the full branch disk. -/
def cubicMeridianTripleLiftInDisk {r : ℝ} (u : Metric.ball (0 : ℂ) r) : Path u u where
  toFun t := ⟨cubicMeridianLift u.val (3 * t.val), by
    simpa only [Metric.mem_ball, dist_zero_right, cubicMeridianLift_norm] using u.property⟩
  continuous_toFun := ((cubicMeridianLift_continuous u.val).comp
    (continuous_const.mul continuous_subtype_val)).subtype_mk _
  source' := Subtype.ext (by
    change cubicMeridianLift u.val (3 * 0) = u.val
    rw [mul_zero, cubicMeridianLift_start])
  target' := Subtype.ext (by
    change cubicMeridianLift u.val (3 * 1) = u.val
    rw [mul_one, cubicMeridianLift_three])

theorem cubicMeridianTripleLiftInDisk_homotopic_refl {r : ℝ} (u : Metric.ball (0 : ℂ) r) :
    (cubicMeridianTripleLiftInDisk u).Homotopic (Path.refl u) := by
  letI : ContractibleSpace (Metric.ball (0 : ℂ) r) := (convex_ball 0 r).contractibleSpace ⟨u.val, u.property⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

end

end Uniruledness.AbelianCover

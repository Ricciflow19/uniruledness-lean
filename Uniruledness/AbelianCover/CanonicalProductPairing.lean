import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# The canonical pairing with a split class on a product
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- The canonical class comes from the first factor. The dimension
relations force exactly two powers of the first class and (m) of
the second class in the top-degree pairing. -/
theorem canonical_mul_splitClass_power (k a b : R) (m : ℕ)
    (ha : k * a ^ 3 = 0) (hb : b ^ (m + 1) = 0) :
    k * (a + b) ^ (m + 2) = ((m + 2).choose 2 : R) * (k * a ^ 2 * b ^ m) := by
  classical
  rw [add_pow, Finset.mul_sum]
  calc
    _ = k * (a ^ 2 * b ^ (m + 2 - 2) * ((m + 2).choose 2 : R)) := by
      apply Finset.sum_eq_single_of_mem 2 (Finset.mem_range.mpr (by omega))
      intro j hj hj₂
      rcases lt_or_gt_of_ne hj₂ with h | h
      · have hPow : b ^ (m + 2 - j) = b ^ (m + 1) * b ^ (m + 2 - j - (m + 1)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hPow, hb]
        simp
      · have hPow : a ^ j = a ^ 3 * a ^ (j - 3) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hPow]
        calc
          _ = (k * a ^ 3) * (a ^ (j - 3) * b ^ (m + 2 - j) * ((m + 2).choose j : R)) := by ring
          _ = 0 := by rw [ha, zero_mul]
    _ = _ := by rw [Nat.add_sub_cancel]; ring

/-- Integration against a linear top-degree pairing preserves the
strict sign of the surviving product term. -/
theorem canonical_splitClass_pairing_pos (L : R →+ ℝ) (k a b : R) (m : ℕ)
    (ha : k * a ^ 3 = 0) (hb : b ^ (m + 1) = 0) (h : 0 < L (k * a ^ 2 * b ^ m)) :
    0 < L (k * (a + b) ^ (m + 2)) := by
  rw [canonical_mul_splitClass_power k a b m ha hb, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact mul_pos (by exact_mod_cast Nat.choose_pos (show 2 ≤ m + 2 by omega)) h

end Uniruledness.AbelianCover

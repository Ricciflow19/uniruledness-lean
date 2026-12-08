import Mathlib.Data.Nat.Choose.Sum
import Uniruledness.AbelianCover.BranchData
import Uniruledness.AppendixA.AdmissibilityBridges

/-!
# Canonical intersections on the cover and on its products
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

/-- The quadratic expression in the pullback coordinates and exceptional coefficients. -/
noncomputable def canonicalCoverQuadratic (x y z : ℝ) (u : CoverCharacter → ℝ) : ℝ :=
  27 * ((2 / 3 : ℝ) * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z)) -
    2 * x * (∑ i, u i) + 2 * ∑ i, u i ^ 2

/-- The augmentation condition cancels the mixed term and leaves a strictly positive pairing. -/
theorem canonicalCoverQuadratic_pos (x y z : ℝ) (u : CoverCharacter → ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : (∑ i, u i) = 0) :
    0 < canonicalCoverQuadratic x y z u := by
  unfold canonicalCoverQuadratic
  rw [hu, mul_zero, sub_zero]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by norm_num) (AppendixA.l_intersectionPolynomial_pos x y z hx hy hz))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg (u i)))

/-- The product expansion has one surviving term when the threefold class can occur
only to degree two and the other class can occur only to degree m. -/
theorem canonicalProduct_expansion {A : Type*} [CommRing A] (m : ℕ) (k a b : A)
    (ha : k * a ^ 3 = 0) (hb : b ^ (m + 1) = 0) :
    k * (a + b) ^ (m + 2) = ((m + 2).choose 2 : A) * (k * a ^ 2) * b ^ m := by
  rw [add_pow, Finset.mul_sum, Finset.sum_eq_single 2]
  · rw [show m + 2 - 2 = m by omega]
    ring
  · intro i _ hne
    by_cases hi : i < 2
    · have hPow : b ^ (m + 2 - i) = 0 := by
        calc
          _ = b ^ (m + 1) * b ^ (m + 2 - i - (m + 1)) := by
            rw [← pow_add]
            congr 1
            omega
          _ = 0 := by rw [hb, zero_mul]
      simp [hPow]
    · have hPow : k * a ^ i = 0 := by
        calc
          _ = k * (a ^ 3 * a ^ (i - 3)) := by
            rw [← pow_add]
            congr 1
            omega
          _ = 0 := by rw [← mul_assoc, ha, zero_mul]
      calc
        _ = (k * a ^ i) * b ^ (m + 2 - i) * ((m + 2).choose i : A) := by ring
        _ = 0 := by rw [hPow, zero_mul, zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem canonicalProduct_coefficient_pos (m : ℕ) (threefold torus : ℝ)
    (hThreefold : 0 < threefold) (hTorus : 0 < torus) :
    0 < ((m + 2).choose 2 : ℝ) * threefold * torus := by
  have h : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
  exact mul_pos (mul_pos (by exact_mod_cast h) hThreefold) hTorus

end Uniruledness.AbelianCover

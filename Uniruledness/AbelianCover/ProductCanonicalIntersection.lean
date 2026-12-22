import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.Positivity

/-!
# The canonical intersection in the product argument
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {R : Type*} [CommSemiring R]

/-- In the binomial expansion of the canonical intersection on a product,
the threefold dimension bound and the second factor's dimension bound
leave exactly the term with two powers from the threefold. -/
theorem productCanonicalIntersection_eq (m : ℕ) (c α β : R)
    (hα : c * α ^ 3 = 0) (hβ : β ^ (m + 1) = 0) :
    c * (α + β) ^ (m + 2) =
      ((m + 2).choose 2 : R) * (c * α ^ 2 * β ^ m) := by
  rw [add_pow, Finset.mul_sum, Finset.sum_eq_single 2]
  · rw [show m + 2 - 2 = m by omega]
    ac_rfl
  · intro i hi hi₂
    by_cases h : i < 2
    · have hPow : β ^ (m + 2 - i) = 0 := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ m + 2 - i by omega)
        rw [hk, pow_add, hβ, zero_mul]
      rw [hPow, mul_zero, zero_mul, mul_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
      rw [hk, pow_add α]
      have hFac : c * (α ^ 3 * α ^ k * β ^ (m + 2 - (3 + k)) * ↑((m + 2).choose (3 + k))) =
          (c * α ^ 3) * (α ^ k * β ^ (m + 2 - (3 + k)) * ↑((m + 2).choose (3 + k))) := by
        ac_rfl
      rw [hFac, hα, zero_mul]
  · intro hi
    exfalso
    apply hi
    exact Finset.mem_range.mpr (by omega)

section

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- If the surviving product degree factors as the threefold canonical
degree times the second factor's positive volume, the entire canonical
intersection in dimension m + 3 is strictly positive. -/
theorem productCanonicalIntersection_degree_pos
    (m : ℕ) (c α β : A) (degree : A →ₗ[ℝ] ℝ)
    (hα : c * α ^ 3 = 0) (hβ : β ^ (m + 1) = 0)
    (pairing volume : ℝ) (hp : 0 < pairing) (hv : 0 < volume)
    (hDegree : degree (c * α ^ 2 * β ^ m) = pairing * volume) :
    0 < degree (c * (α + β) ^ (m + 2)) := by
  rw [productCanonicalIntersection_eq m c α β hα hβ]
  have hs : (↑((m + 2).choose 2) : A) * (c * α ^ 2 * β ^ m) =
      (↑((m + 2).choose 2) : ℝ) • (c * α ^ 2 * β ^ m) := by
    rw [Algebra.smul_def, map_natCast]
  rw [hs, map_smul, hDegree, smul_eq_mul]
  have h : 0 < (m + 2).choose 2 := Nat.choose_pos (by omega)
  exact mul_pos (Nat.cast_pos.mpr h) (mul_pos hp hv)

end

end Uniruledness.AbelianCover

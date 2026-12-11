import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring.Basic

/-!
# Mixed top powers of commuting square-zero generators
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {A I : Type*} [CommRing A]

private theorem sqZero_add_pow_succ (x y : A) (hx : x ^ 2 = 0) (n : ℕ) :
    (x + y) ^ (n + 1) = y ^ (n + 1) + (n + 1) • (x * y ^ n) := by
  induction n with
  | zero => simp [add_comm]
  | succ n ih =>
    rw [pow_succ (x + y), ih]
    calc
      _ = y ^ (n + 1) * y + (n + 1 + 1) • (x * (y ^ (n + 1))) +
          (n + 1) • (x ^ 2 * y ^ n) := by
        simp only [nsmul_eq_mul, Nat.cast_succ, pow_succ y n]
        ring
      _ = _ := by rw [hx, zero_mul, nsmul_zero, add_zero, ← pow_succ]

/-- For commuting square-zero generators, the top power of their sum
is the product times the factorial. The next power vanishes. -/
theorem sum_squareZero_pow_card (s : Finset I) (v : I → A) (hv : ∀ i, v i ^ 2 = 0) :
    (∑ i ∈ s, v i) ^ s.card = s.card.factorial • ∏ i ∈ s, v i ∧
      (∑ i ∈ s, v i) ^ (s.card + 1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    constructor
    · rw [sqZero_add_pow_succ (v i) _ (hv i), ih.2, ih.1, zero_add, Nat.factorial_succ]
      simp only [nsmul_eq_mul, Nat.cast_mul]
      ring
    · rw [sqZero_add_pow_succ (v i) _ (hv i), pow_succ (∑ j ∈ s, v j) (s.card + 1),
        ih.2, zero_mul, mul_zero, nsmul_zero, add_zero]

private theorem mul_add_pow_of_mul_eq_zero (x y z : A) (hz : z * x = 0) (n : ℕ) :
    z * (x + y) ^ n = z * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x + y), ← mul_assoc, ih, mul_add, pow_succ y, ← mul_assoc]
    have h : z * y ^ n * x = 0 := by
      rw [mul_right_comm, hz, zero_mul]
    rw [h, zero_add]

/-- The mixed volume with one diagonal perturbation is the sum of the
products obtained by changing its diagonal entry in each position. -/
theorem diagonalMixedVolume_eq_sum (s : Finset I) (v w q : I → A) (hv : ∀ i, v i ^ 2 = 0) :
    (∑ i ∈ s, q i * v i) * (∑ i ∈ s, w i * v i) ^ (s.card - 1) =
      (s.card - 1).factorial •
        ((∑ i ∈ s, q i * ∏ j ∈ s.erase i, w j) * ∏ i ∈ s, v i) := by
  classical
  let l (i : I) := w i * v i
  have hL (i : I) : l i ^ 2 = 0 := by
    rw [show l i = w i * v i from rfl, mul_pow, hv, mul_zero]
  have hOne (i : I) (hi : i ∈ s) :
      (q i * v i) * (∑ j ∈ s, l j) ^ (s.card - 1) =
        (s.card - 1).factorial •
          ((q i * ∏ j ∈ s.erase i, w j) * ∏ j ∈ s, v j) := by
    let m := s.erase i
    have hm : m.card = s.card - 1 := Finset.card_erase_of_mem hi
    have hSum : (∑ j ∈ s, l j) = l i + ∑ j ∈ m, l j := by
      simpa only [add_comm] using (Finset.sum_erase_add s l hi).symm
    have hZ : (q i * v i) * l i = 0 := by
      calc
        _ = q i * w i * v i ^ 2 := by dsimp [l]; ring
        _ = _ := by rw [hv, mul_zero]
    have hPow := (sum_squareZero_pow_card m l hL).1
    rw [hSum, mul_add_pow_of_mul_eq_zero _ _ _ hZ, ← hm, hPow]
    have hProd : v i * ∏ j ∈ m, v j = ∏ j ∈ s, v j := by
      rw [mul_comm]
      exact Finset.prod_erase_mul _ _ hi
    change _ = _ • ((q i * ∏ j ∈ m, w j) * ∏ j ∈ s, v j)
    rw [← hProd]
    simp only [l, Finset.prod_mul_distrib, nsmul_eq_mul]
    ring
  change (∑ i ∈ s, q i * v i) * (∑ i ∈ s, l i) ^ (s.card - 1) = _
  rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ s, (s.card - 1).factorial • ((q i * ∏ j ∈ s.erase i, w j) * ∏ j ∈ s, v j) :=
      Finset.sum_congr rfl hOne
    _ = _ := by simp only [nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]

end Uniruledness.AbelianCover

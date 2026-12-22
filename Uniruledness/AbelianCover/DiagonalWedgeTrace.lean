import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Real.Basic
import Uniruledness.AbelianCover.DiagonalMixedVolume

/-!
# The relative trace in a diagonal top-degree wedge product
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

variable {A I : Type*} [CommRing A] [Algebra ℝ A] [DecidableEq I]

/-- In the algebra of the commuting diagonal two-forms, one insertion
of a second form multiplies the top power by the relative trace,
with the factor given by the complex dimension. -/
theorem diagonalWedge_relativeTrace (s : Finset I) (v : I → A) (w r : I → ℝ)
    (hs : s.Nonempty) (hZero : ∀ i, v i ^ 2 = 0) (hW : ∀ i ∈ s, w i ≠ 0) :
    s.card • ((∑ i ∈ s, algebraMap ℝ A (r i) * v i) *
        (∑ i ∈ s, algebraMap ℝ A (w i) * v i) ^ (s.card - 1)) =
      algebraMap ℝ A (∑ i ∈ s, r i / w i) * (∑ i ∈ s, algebraMap ℝ A (w i) * v i) ^ s.card := by
  let φ := algebraMap ℝ A
  let a (i : I) := φ (w i)
  let b (i : I) := φ (r i)
  change s.card • ((∑ i ∈ s, b i * v i) * (∑ i ∈ s, a i * v i) ^ (s.card - 1)) =
    φ (∑ i ∈ s, r i / w i) * (∑ i ∈ s, a i * v i) ^ s.card
  have hSq (i : I) : (a i * v i) ^ 2 = 0 := by rw [mul_pow, hZero, mul_zero]
  have hSum : (∑ i ∈ s, b i * ∏ j ∈ s.erase i, a j) =
      φ (∑ i ∈ s, r i / w i) * ∏ j ∈ s, a j := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hDiv : φ (r i / w i) * a i = b i := by
      rw [← map_mul, div_mul_cancel₀ _ (hW i hi)]
    rw [← Finset.prod_erase_mul _ _ hi, ← mul_assoc, mul_right_comm, hDiv]
  have hFact : s.card * (s.card - 1).factorial = s.card.factorial := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs)
    rw [hn, Nat.factorial_succ, Nat.succ_sub_one]
  rw [diagonalMixedVolume_eq_sum s v a b hZero, (sum_squareZero_pow_card s (fun i => a i * v i) hSq).1,
    hSum, smul_smul, hFact, Finset.prod_mul_distrib]
  simp only [nsmul_eq_mul]
  ring

end Uniruledness.AbelianCover

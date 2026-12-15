import Uniruledness.AbelianCover.FiniteSquareGridApproximation

/-! Each normalized square grid cell interpolates only its four
vertex values. -/

namespace Uniruledness.AbelianCover

open BigOperators Finset Set
open scoped unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine coordinates on a grid subinterval. -/
def intervalGridCell {n : ℕ} (k : Fin n) (s : I) : I :=
  ⟨((k.val : ℝ) + s.val) / n,
    div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) (Nat.cast_nonneg _),
    div_le_one_of_le₀
      (by
        have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
        linarith [s.property.2])
      (Nat.cast_nonneg _)⟩

theorem continuous_intervalGridCell {n : ℕ} (k : Fin n) :
    Continuous (intervalGridCell k) := by
  apply Continuous.subtype_mk
  exact (continuous_const.add continuous_subtype_val).div_const _

theorem intervalGridCell_zero {n : ℕ} (k : Fin n) : intervalGridCell k 0 = intervalGridVertex n k.castSucc := by
  apply Subtype.ext
  simp [intervalGridCell, intervalGridVertex]

theorem intervalGridCell_one {n : ℕ} (k : Fin n) : intervalGridCell k 1 = intervalGridVertex n k.succ := by
  apply Subtype.ext
  simp [intervalGridCell, intervalGridVertex, Nat.cast_add]

/-- On a normalized subinterval, interpolation is affine between
the two adjacent values. -/
theorem sum_intervalGridWeight_smul_cell
    {n : ℕ} (k : Fin n) (s : I) (v : Fin (n + 1) → E) :
    ∑ j, intervalGridWeight n j (intervalGridCell k s) • v j =
      (1 - s.val) • v k.castSucc + s.val • v k.succ := by
  classical
  let t := intervalGridCell k s
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_le k.val |>.trans_lt k.isLt))
  have ht : (n : ℝ) * t.val = (k.val : ℝ) + s.val := by
    change (n : ℝ) * (((k.val : ℝ) + s.val) / n) = _
    field_simp
  have hL : (k.val : ℝ) ≤ (n : ℝ) * t.val := by rw [ht]; linarith [s.property.1]
  have hR : (n : ℝ) * t.val ≤ (k.val : ℝ) + 1 := by rw [ht]; linarith [s.property.2]
  have hNe : (k.castSucc : Fin (n + 1)) ≠ k.succ := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at he
    omega
  have hSum : ∑ j, intervalGridWeight n j t • v j =
      ∑ j ∈ ({k.castSucc, k.succ} : Finset (Fin (n + 1))), intervalGridWeight n j t • v j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hJ : j ≠ k.castSucc ∧ j ≠ k.succ := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hj
    rw [intervalGridWeight_cell_other k j t hL hR hJ.1 hJ.2, zero_smul]
  change ∑ j, intervalGridWeight n j t • v j = _
  rw [hSum, sum_pair hNe, intervalGridWeight_cell_left k t hL hR, intervalGridWeight_cell_right k t hL hR, ht, add_sub_cancel_left]

/-- Bilinear interpolation on one normalized square cell. -/
def bilinearSquarePatch (a b c d : E) (z : I × I) : E :=
  (1 - z.1.val) • ((1 - z.2.val) • a + z.2.val • b) +
    z.1.val • ((1 - z.2.val) • c + z.2.val • d)

/-- A square grid agrees on a cell with the bilinear patch made from
its four vertex values. -/
theorem squareGridInterpolate_cell_eq
    {n : ℕ} (v : Fin (n + 1) × Fin (n + 1) → E) (i j : Fin n) (z : I × I) :
    squareGridInterpolate n v (intervalGridCell i z.1, intervalGridCell j z.2) =
      bilinearSquarePatch (v (i.castSucc, j.castSucc)) (v (i.castSucc, j.succ))
        (v (i.succ, j.castSucc)) (v (i.succ, j.succ)) z := by
  rw [squareGridInterpolate, Fintype.sum_prod_type]
  simp only [mul_smul, ← Finset.smul_sum]
  rw [sum_intervalGridWeight_smul_cell]
  simp only [sum_intervalGridWeight_smul_cell, bilinearSquarePatch]

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UnitInterval

/-! Piecewise linear weights on a uniform grid of the unit interval.
On each grid subinterval only the two endpoint weights can be nonzero. -/

namespace Uniruledness.AbelianCover

open BigOperators Finset Set Topology
open scoped unitInterval

noncomputable section

/-- The tent weight associated with vertex `k` of the grid with `n`
equal subintervals. -/
def intervalGridWeight (n : ℕ) (k : Fin (n + 1)) (t : I) : ℝ :=
  max 0 (1 - |(n : ℝ) * t.val - (k.val : ℝ)|)

theorem continuous_intervalGridWeight (n : ℕ) (k : Fin (n + 1)) :
    Continuous (intervalGridWeight n k) := by
  unfold intervalGridWeight
  fun_prop

theorem intervalGridWeight_nonneg (n : ℕ) (k : Fin (n + 1)) (t : I) :
    0 ≤ intervalGridWeight n k t := le_max_left _ _

theorem intervalGridWeight_eq_zero_of_one_le (n : ℕ) (k : Fin (n + 1)) (t : I)
    (h : 1 ≤ |(n : ℝ) * t.val - (k.val : ℝ)|) :
    intervalGridWeight n k t = 0 :=
  max_eq_left (sub_nonpos.mpr h)

/-- Every point of the unit interval lies in at least one grid
subinterval when the number of subintervals is positive. -/
theorem exists_intervalGrid_cell {n : ℕ} (hn : 0 < n) (t : I) :
    ∃ k : Fin n, (k.val : ℝ) ≤ (n : ℝ) * t.val ∧ (n : ℝ) * t.val ≤ (k.val : ℝ) + 1 := by
  let y := (n : ℝ) * t.val
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) t.property.1
  have hyN : y ≤ (n : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) t.property.2
  let m := ⌊y⌋₊
  have hm : (m : ℝ) ≤ y := Nat.floor_le hy
  have hym : y < (m : ℝ) + 1 := Nat.lt_floor_add_one y
  by_cases h : m < n
  · exact ⟨⟨m, h⟩, hm, hym.le⟩
  · have hcast : (n : ℝ) ≤ m := Nat.cast_le.mpr (le_of_not_gt h)
    have hyEq : y = (n : ℝ) := le_antisymm hyN (hcast.trans hm)
    refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
    · change ((n - 1 : ℕ) : ℝ) ≤ y
      rw [hyEq]
      exact Nat.cast_le.mpr (Nat.sub_le _ _)
    · change y ≤ ((n - 1 : ℕ) : ℝ) + 1
      rw [hyEq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith

/-- The weight at the left endpoint in its cell. -/
theorem intervalGridWeight_cell_left {n : ℕ} (k : Fin n) (t : I)
    (hL : (k.val : ℝ) ≤ (n : ℝ) * t.val) (hR : (n : ℝ) * t.val ≤ (k.val : ℝ) + 1) :
    intervalGridWeight n k.castSucc t = 1 - ((n : ℝ) * t.val - (k.val : ℝ)) := by
  unfold intervalGridWeight
  rw [Fin.val_castSucc, abs_of_nonneg (sub_nonneg.mpr hL), max_eq_right (by linarith)]

/-- The weight at the right endpoint in its cell. -/
theorem intervalGridWeight_cell_right {n : ℕ} (k : Fin n) (t : I)
    (hL : (k.val : ℝ) ≤ (n : ℝ) * t.val) (hR : (n : ℝ) * t.val ≤ (k.val : ℝ) + 1) :
    intervalGridWeight n k.succ t = (n : ℝ) * t.val - (k.val : ℝ) := by
  unfold intervalGridWeight
  rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, abs_of_nonpos (sub_nonpos.mpr hR), max_eq_right (by linarith)]
  ring

/-- Only the two endpoints of a cell can have nonzero weights at
points of that cell. -/
theorem intervalGridWeight_cell_other {n : ℕ} (k : Fin n) (j : Fin (n + 1)) (t : I)
    (hL : (k.val : ℝ) ≤ (n : ℝ) * t.val) (hR : (n : ℝ) * t.val ≤ (k.val : ℝ) + 1)
    (hJ₀ : j ≠ k.castSucc) (hJ₁ : j ≠ k.succ) : intervalGridWeight n j t = 0 := by
  have h₀ : j.val ≠ k.val := fun h => hJ₀ (Fin.ext h)
  have h₁ : j.val ≠ k.val + 1 := fun h => hJ₁ (Fin.ext h)
  apply intervalGridWeight_eq_zero_of_one_le
  by_cases h : j.val < k.val
  · have hCast : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
      exact_mod_cast h
    exact le_abs_self _ |>.trans' (by linarith)
  · have hCast : (k.val : ℝ) + 2 ≤ (j.val : ℝ) := by
      exact_mod_cast (by omega : k.val + 2 ≤ j.val)
    exact (by linarith : 1 ≤ -((n : ℝ) * t.val - (j.val : ℝ))).trans (neg_le_abs _)

/-- Grid weights form a partition of unity. -/
theorem sum_intervalGridWeight {n : ℕ} (hn : 0 < n) (t : I) :
    ∑ j : Fin (n + 1), intervalGridWeight n j t = 1 := by
  obtain ⟨k, hL, hR⟩ := exists_intervalGrid_cell hn t
  classical
  have hNe : (k.castSucc : Fin (n + 1)) ≠ k.succ := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at he
    omega
  have hSum : ∑ j : Fin (n + 1), intervalGridWeight n j t =
      ∑ j ∈ ({k.castSucc, k.succ} : Finset (Fin (n + 1))), intervalGridWeight n j t := by
    symm
    apply Finset.sum_subset (subset_univ _)
    intro j _ hj
    have hJ : j ≠ k.castSucc ∧ j ≠ k.succ := by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hj
    exact intervalGridWeight_cell_other k j t hL hR hJ.1 hJ.2
  rw [hSum, sum_pair hNe, intervalGridWeight_cell_left k t hL hR, intervalGridWeight_cell_right k t hL hR]
  ring

/-- A nonzero grid weight uses a vertex within one grid spacing. -/
theorem abs_sub_gridVertex_lt_inv_of_intervalGridWeight_pos {n : ℕ} (hn : 0 < n)
    {k : Fin (n + 1)} {t : I} (h : 0 < intervalGridWeight n k t) :
    |t.val - (k.val : ℝ) / n| < (n : ℝ)⁻¹ := by
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hA : |(n : ℝ) * t.val - (k.val : ℝ)| < 1 := by
    by_contra! h'
    rw [intervalGridWeight_eq_zero_of_one_le n k t h'] at h
    exact (lt_irrefl 0) h
  have hEq : t.val - (k.val : ℝ) / n = ((n : ℝ) * t.val - (k.val : ℝ)) / n := by field_simp
  rw [hEq, abs_div, abs_of_pos hN, ← one_div]
  exact div_lt_div_of_pos_right hA hN

end

end Uniruledness.AbelianCover

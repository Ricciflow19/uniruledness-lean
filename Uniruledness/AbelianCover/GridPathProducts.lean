import Mathlib.Algebra.Group.Basic

/-!
# Path products on a rectangular grid
-/

namespace Uniruledness.AbelianCover

variable {G : Type*} [Group G]

/-- The ordered product of edge labels along a row or column. -/
def gridPathProduct (edge : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => gridPathProduct edge n * edge n

/-- A rectangular grid whose cells commute has equal path products along
the two boundary paths from its first to its last corner. -/
theorem gridPathProduct_boundary_eq (H V : ℕ → ℕ → G) (m n : ℕ)
    (hCell : ∀ i < m, ∀ j < n, H i j * V i (j + 1) = V i j * H (i + 1) j) :
    gridPathProduct (H 0) n * gridPathProduct (fun i => V i n) m =
      gridPathProduct (fun i => V i 0) m * gridPathProduct (H m) n := by
  have hRow (i : ℕ) (hi : i < m) (k : ℕ) (hk : k ≤ n) :
      gridPathProduct (H i) k * V i k = V i 0 * gridPathProduct (H (i + 1)) k := by
    induction k with
    | zero => simp [gridPathProduct]
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      change (gridPathProduct (H i) k * H i k) * V i (k + 1) =
        V i 0 * (gridPathProduct (H (i + 1)) k * H (i + 1) k)
      rw [mul_assoc, hCell i hi k hk', ← mul_assoc, ih (Nat.le_of_lt hk'), mul_assoc]
  have hGrid (j : ℕ) (hj : j ≤ m) :
      gridPathProduct (H 0) n * gridPathProduct (fun i => V i n) j =
        gridPathProduct (fun i => V i 0) j * gridPathProduct (H j) n := by
    induction j with
    | zero => simp [gridPathProduct]
    | succ j ih =>
      have hj' : j < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      change gridPathProduct (H 0) n * (gridPathProduct (fun i => V i n) j * V j n) =
        (gridPathProduct (fun i => V i 0) j * V j 0) * gridPathProduct (H (j + 1)) n
      rw [← mul_assoc, ih (Nat.le_of_lt hj'), mul_assoc, hRow j hj' n (Nat.le_refl n), ← mul_assoc]
  exact hGrid m (Nat.le_refl m)

end Uniruledness.AbelianCover

import Mathlib.Tactic.Group
import Uniruledness.AbelianCover.GridPathProducts

/-!
# Decomposing the outer boundary of a row of rectangles
-/

namespace Uniruledness.AbelianCover

variable {G : Type*} [Group G]

/-- The boundary of one rectangle, starting with its bottom edge. -/
def gridStripCellBoundary (bottom top vertical : ℕ → G) (j : ℕ) : G :=
  bottom j * vertical (j + 1) * (top j)⁻¹ * (vertical j)⁻¹

/-- The boundary of the first `n` rectangles of a row, based at the
bottom-left corner of the row. -/
def gridStripOuterBoundary (bottom top vertical : ℕ → G) (n : ℕ) : G :=
  gridPathProduct bottom n * vertical n * (gridPathProduct top n)⁻¹ * (vertical 0)⁻¹

/-- Adding a rectangle multiplies the boundary class by the new cell
boundary transported along the preceding bottom edges. -/
theorem gridStripOuterBoundary_succ (bottom top vertical : ℕ → G) (n : ℕ) :
    gridStripOuterBoundary bottom top vertical (n + 1) =
      (gridPathProduct bottom n * gridStripCellBoundary bottom top vertical n *
        (gridPathProduct bottom n)⁻¹) * gridStripOuterBoundary bottom top vertical n := by
  simp only [gridStripOuterBoundary, gridStripCellBoundary, gridPathProduct]
  group

/-- The full boundary is the reverse-ordered product of all transported
cell boundaries. The identity holds in a noncommutative group. -/
theorem gridStripOuterBoundary_eq_transported_cell_product (bottom top vertical : ℕ → G) (n : ℕ) :
    MulOpposite.op (gridStripOuterBoundary bottom top vertical n) =
      gridPathProduct (fun j => MulOpposite.op
        (gridPathProduct bottom j * gridStripCellBoundary bottom top vertical j * (gridPathProduct bottom j)⁻¹)) n := by
  induction n with
  | zero => simp [gridStripOuterBoundary, gridPathProduct]
  | succ n ih =>
    rw [gridStripOuterBoundary_succ, MulOpposite.op_mul, ih, gridPathProduct]

end Uniruledness.AbelianCover

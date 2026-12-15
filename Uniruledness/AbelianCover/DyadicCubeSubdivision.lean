import Uniruledness.AbelianCover.CubeMidpointSubdivision
import Uniruledness.AbelianCover.SquareGridCellInterpolation
import Uniruledness.AbelianCover.SquareGridHomotopyGluing

/-! Dyadic subdivisions in a coordinate express the class of a
based cube in terms of the classes on its normalized cells. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

variable {N X : Type*} [DecidableEq N] [Nonempty N] [TopologicalSpace X] {x : X}

/-- Affine inclusion of a grid subcell along one coordinate. -/
def cubeAxisCell (i : N) {n : ℕ} (k : Fin n) : C(N → I, N → I) :=
  ⟨fun z => update z i (intervalGridCell k (z i)), continuous_id.update i
    ((continuous_intervalGridCell k).comp (continuous_apply i))⟩

/-- A based cube is constant on the coordinate grid slices. -/
def CubeAxisGridConstant (p : C(N → I, X)) (i : N) (n : ℕ) (x : X) : Prop :=
  ∀ (j : Fin (n + 1)) (z : N → I), z i = intervalGridVertex n j → p z = x

/-- A coordinate grid cell is a based cube when its cut faces
map to the basepoint. -/
def genLoopAxisCell (p : GenLoop N X x) (i : N) {n : ℕ} (k : Fin n)
    (h : CubeAxisGridConstant p.val i n x) : GenLoop N X x :=
  ⟨p.val.comp (cubeAxisCell i k), fun z hz => by
    obtain ⟨j, hj⟩ := hz
    change p (cubeAxisCell i k z) = x
    by_cases hji : j = i
    · subst j
      rcases hj with h0 | h1
      · apply h k.castSucc
        change update z i (intervalGridCell k (z i)) i = _
        rw [update_self, h0, intervalGridCell_zero]
      · apply h k.succ
        change update z i (intervalGridCell k (z i)) i = _
        rw [update_self, h1, intervalGridCell_one]
    · apply GenLoop.boundary p
      refine ⟨j, ?_⟩
      change update z i (intervalGridCell k (z i)) j = 0 ∨ update z i (intervalGridCell k (z i)) j = 1
      rwa [update_of_ne hji]⟩

private def doubledGridVertex {n : ℕ} (s : Bool) (j : Fin (n + 1)) : Fin (n * 2 + 1) :=
  ⟨j.val + if s then n else 0, by cases s <;> simp <;> omega⟩

private def doubledGridCell {n : ℕ} (s : Bool) (j : Fin n) : Fin (n * 2) :=
  ⟨j.val + if s then n else 0, by cases s <;> simp <;> omega⟩

private theorem cubeHalf_gridVertex {n : ℕ} (hn : 0 < n) (i : N) (s : Bool)
    (k : Fin (n + 1)) (z : N → I) (hz : z i = intervalGridVertex n k) :
    cubeHalf i s z i = intervalGridVertex (n * 2) (doubledGridVertex s k) := by
  apply Subtype.ext
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  cases s <;>
    simp [hz, intervalGridVertex, doubledGridVertex, Nat.cast_mul, Nat.cast_add] <;>
    field_simp <;> ring

private theorem cubeHalf_axisCell {n : ℕ} (i : N) (s : Bool) (k : Fin n) (z : N → I) :
    cubeHalf i s (cubeAxisCell i k z) = cubeAxisCell i (doubledGridCell s k) z := by
  funext j
  by_cases h : j = i
  · subst j
    apply Subtype.ext
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_le k.val |>.trans_lt k.isLt))
    cases s <;>
      simp [cubeAxisCell, intervalGridCell, doubledGridCell, Nat.cast_mul, Nat.cast_add] <;>
      field_simp <;> ring
  · rw [cubeHalf_apply_other i s _ h]
    simp [cubeAxisCell, update_of_ne h]

private theorem doubledGridVertex_midpoint {n : ℕ} (hn : 0 < n) :
    (intervalGridVertex (n * 2) (doubledGridVertex false (Fin.last n))).val = 1 / 2 := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  simp [intervalGridVertex, doubledGridVertex, Nat.cast_mul]
  field_simp

/-- If every dyadic cut face is at the basepoint, membership of the
classes of the coordinate cells in a subgroup implies membership of
the class of the original cube. -/
theorem genLoop_class_mem_subgroup_of_dyadic_axis_cells
    (G : Subgroup (HomotopyGroup N X x)) (i : N) (m : ℕ)
    (p : GenLoop N X x) (h : CubeAxisGridConstant p.val i (2 ^ m) x)
    (hCells : ∀ k : Fin (2 ^ m), (Quotient.mk'' (genLoopAxisCell p i k h) : HomotopyGroup N X x) ∈ G) :
    (Quotient.mk'' p : HomotopyGroup N X x) ∈ G := by
  induction m generalizing p with
  | zero =>
    let k : Fin (2 ^ 0) := ⟨0, by decide⟩
    have hEq : genLoopAxisCell p i k h = p := by
      apply GenLoop.ext
      intro z
      change p (cubeAxisCell i k z) = p z
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        change update z i (intervalGridCell k (z i)) i = z i
        rw [update_self]
        apply Subtype.ext
        change ((0 : ℝ) + (z i).val) / ((2 ^ 0 : ℕ) : ℝ) = (z i).val
        norm_num
      · exact update_of_ne hj _ _
    exact Eq.mp (congrArg (fun q : GenLoop N X x => (Quotient.mk'' q : HomotopyGroup N X x) ∈ G) hEq)
      (hCells k)
  | succ m ih =>
    let n := 2 ^ m
    have hn : 0 < n := pow_pos (by decide) _
    have h' : CubeAxisGridConstant p.val i (n * 2) x := h
    have hCells' (k : Fin (n * 2)) :
        (Quotient.mk'' (genLoopAxisCell p i k h') : HomotopyGroup N X x) ∈ G := hCells k
    have hMid : ∀ z : N → I, (z i).val = 1 / 2 → p z = x := by
      intro z hz
      apply h' (doubledGridVertex false (Fin.last n)) z
      exact Subtype.ext (hz.trans (doubledGridVertex_midpoint hn).symm)
    have hHalf (s : Bool) : CubeAxisGridConstant (genLoopHalf p i s hMid).val i n x := by
      intro k z hz
      exact h' (doubledGridVertex s k) (cubeHalf i s z) (cubeHalf_gridVertex hn i s k z hz)
    have hCellHalf (s : Bool) (k : Fin n) :
        (Quotient.mk'' (genLoopAxisCell (genLoopHalf p i s hMid) i k (hHalf s)) : HomotopyGroup N X x) ∈ G := by
      have hEq : genLoopAxisCell (genLoopHalf p i s hMid) i k (hHalf s) =
          genLoopAxisCell p i (doubledGridCell s k) h' := by
        apply GenLoop.ext
        intro z
        change p (cubeHalf i s (cubeAxisCell i k z)) = p (cubeAxisCell i (doubledGridCell s k) z)
        rw [cubeHalf_axisCell]
      exact Eq.mpr (congrArg (fun q : GenLoop N X x => (Quotient.mk'' q : HomotopyGroup N X x) ∈ G) hEq)
        (hCells' (doubledGridCell s k))
    have hl := ih (genLoopHalf p i false hMid) (hHalf false) (hCellHalf false)
    have hr := ih (genLoopHalf p i true hMid) (hHalf true) (hCellHalf true)
    have hMul := HomotopyGroup.mul_spec (i := i) (p := genLoopHalf p i true hMid)
      (q := genLoopHalf p i false hMid)
    rw [transAt_genLoopHalf] at hMul
    exact Eq.mp (congrArg (fun q : HomotopyGroup N X x => q ∈ G) hMul) (G.mul_mem hr hl)

theorem cubeAxisCell_preserves_other_grid
    {n m : ℕ} (p : GenLoop N X x) {i j : N} (hij : j ≠ i)
    (k : Fin n) (hi : CubeAxisGridConstant p.val i n x)
    (hj : CubeAxisGridConstant p.val j m x) :
    CubeAxisGridConstant (genLoopAxisCell p i k hi).val j m x := by
  intro l z hz
  apply hj l (cubeAxisCell i k z)
  change update z i _ j = _
  rwa [update_of_ne hij]

/-- Restrict a two-loop with constant grid edges to a normalized
square cell of its grid. -/
def genLoopSquareGridCell {n : ℕ} (p : GenLoop (Fin 2) X x) (i j : Fin n)
    (h₀ : CubeAxisGridConstant p.val 0 n x) (h₁ : CubeAxisGridConstant p.val 1 n x) :
    GenLoop (Fin 2) X x :=
  genLoopAxisCell (genLoopAxisCell p 0 i h₀) 1 j (cubeAxisCell_preserves_other_grid p (by decide) i h₀ h₁)

theorem genLoopSquareGridCell_apply {n : ℕ} (p : GenLoop (Fin 2) X x) (i j : Fin n)
    (h₀ : CubeAxisGridConstant p.val 0 n x) (h₁ : CubeAxisGridConstant p.val 1 n x)
    (z : Fin 2 → I) :
    genLoopSquareGridCell p i j h₀ h₁ z = p (squareGridCellMap (i, j) z) := by
  change p (cubeAxisCell 0 i (cubeAxisCell 1 j z)) = _
  congr 1
  funext k
  fin_cases k <;> simp [cubeAxisCell, squareGridCellMap]

/-- A based square constant on all edges of a dyadic grid represents
a class in the subgroup generated by its cell classes. -/
theorem genLoop_squareClass_mem_subgroup_of_dyadic_grid
    (G : Subgroup (HomotopyGroup (Fin 2) X x)) (m : ℕ) (p : GenLoop (Fin 2) X x)
    (h₀ : CubeAxisGridConstant p.val 0 (2 ^ m) x) (h₁ : CubeAxisGridConstant p.val 1 (2 ^ m) x)
    (hCells : ∀ i j : Fin (2 ^ m),
      (Quotient.mk'' (genLoopSquareGridCell p i j h₀ h₁) : HomotopyGroup (Fin 2) X x) ∈ G) :
    (Quotient.mk'' p : HomotopyGroup (Fin 2) X x) ∈ G := by
  apply genLoop_class_mem_subgroup_of_dyadic_axis_cells G 0 m p h₀
  intro i
  apply genLoop_class_mem_subgroup_of_dyadic_axis_cells G 1 m _
    (cubeAxisCell_preserves_other_grid p (by decide) i h₀ h₁)
  exact hCells i

end

end Uniruledness.AbelianCover

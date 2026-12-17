import Uniruledness.AbelianCover.SquareGridCellInterpolation
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.LocallyFinite

/-! Cell homotopies on a finite uniform square grid glue when their
restrictions to adjacent sides agree. -/

namespace Uniruledness.AbelianCover

open Finset Function Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

private abbrev Square := Fin 2 → I
private abbrev CellIndex (n : ℕ) := Fin n × Fin n

variable {M : Type*} [TopologicalSpace M]

/-- The affine inclusion of a normalized cell into the square. -/
def squareGridCellMap {n : ℕ} (k : CellIndex n) (z : Square) : Square :=
  ![intervalGridCell k.1 (z 0), intervalGridCell k.2 (z 1)]

/-- The closed region covered by a square grid cell. -/
def squareGridCell {n : ℕ} (k : CellIndex n) : Set Square :=
  {z | (k.1.val : ℝ) ≤ (n : ℝ) * (z 0).val ∧ (n : ℝ) * (z 0).val ≤ (k.1.val : ℝ) + 1 ∧
    (k.2.val : ℝ) ≤ (n : ℝ) * (z 1).val ∧ (n : ℝ) * (z 1).val ≤ (k.2.val : ℝ) + 1}

private def localIntervalCoord {n : ℕ} (k : Fin n) (s : I) : I :=
  projIcc 0 1 zero_le_one ((n : ℝ) * s.val - k.val)

private theorem continuous_localIntervalCoord {n : ℕ} (k : Fin n) :
    Continuous (localIntervalCoord k) :=
  (continuous_projIcc (h := zero_le_one)).comp
    (((continuous_const : Continuous (fun _ : I => (n : ℝ))).mul continuous_subtype_val).sub continuous_const)

/-- The inverse affine coordinates, clamped to the unit square
outside the cell. -/
def squareGridCellCoord {n : ℕ} (k : CellIndex n) (z : Square) : Square :=
  ![localIntervalCoord k.1 (z 0), localIntervalCoord k.2 (z 1)]

theorem continuous_squareGridCellCoord {n : ℕ} (k : CellIndex n) :
    Continuous (squareGridCellCoord k) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_localIntervalCoord k.1).comp (continuous_apply 0)
  · exact (continuous_localIntervalCoord k.2).comp (continuous_apply 1)

private theorem gridCellCoord_val {n : ℕ} (k : Fin n) (t : I) :
    (n : ℝ) * (intervalGridCell k t).val = (k.val : ℝ) + t.val := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_le k.val |>.trans_lt k.isLt))
  change (n : ℝ) * (((k.val : ℝ) + t.val) / n) = _
  field_simp

theorem squareGridCellMap_mem {n : ℕ} (k : CellIndex n) (z : Square) :
    squareGridCellMap k z ∈ squareGridCell k := by
  change (k.1.val : ℝ) ≤ n * (intervalGridCell k.1 (z 0)).val ∧
    n * (intervalGridCell k.1 (z 0)).val ≤ (k.1.val : ℝ) + 1 ∧
    (k.2.val : ℝ) ≤ n * (intervalGridCell k.2 (z 1)).val ∧
    n * (intervalGridCell k.2 (z 1)).val ≤ (k.2.val : ℝ) + 1
  simp only [gridCellCoord_val]
  exact ⟨by linarith [(z 0).property.1], by linarith [(z 0).property.2],
    by linarith [(z 1).property.1], by linarith [(z 1).property.2]⟩

theorem squareGridCellCoord_map {n : ℕ} (k : CellIndex n) (z : Square) :
    squareGridCellCoord k (squareGridCellMap k z) = z := by
  have h (j : Fin n) (u : I) : localIntervalCoord j (intervalGridCell j u) = u := by
    unfold localIntervalCoord
    rw [gridCellCoord_val, add_sub_cancel_left]
    exact projIcc_val zero_le_one u
  funext i
  fin_cases i
  · exact h k.1 (z 0)
  · exact h k.2 (z 1)

private theorem intervalGridCell_localCoord {n : ℕ} (k : Fin n) (t : I)
    (hL : (k.val : ℝ) ≤ n * t.val) (hR : n * t.val ≤ (k.val : ℝ) + 1) :
    intervalGridCell k (localIntervalCoord k t) = t := by
  have hN : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_le k.val |>.trans_lt k.isLt))
  have hV : n * t.val - (k.val : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hC : localIntervalCoord k t = ⟨_, hV⟩ :=
    projIcc_val zero_le_one ⟨_, hV⟩
  apply Subtype.ext
  rw [hC]
  change ((k.val : ℝ) + ((n : ℝ) * t.val - k.val)) / n = t.val
  field_simp <;> ring

theorem squareGridCellMap_coord {n : ℕ} (k : CellIndex n) {z : Square} (hz : z ∈ squareGridCell k) :
    squareGridCellMap k (squareGridCellCoord k z) = z := by
  funext i
  fin_cases i
  · exact intervalGridCell_localCoord k.1 (z 0) hz.1 hz.2.1
  · exact intervalGridCell_localCoord k.2 (z 1) hz.2.2.1 hz.2.2.2

private theorem localIntervalCoord_eq_zero_or_one_of_vertex {n : ℕ} (k : Fin n) (l : Fin (n + 1)) {t : I}
    (hL : (k.val : ℝ) ≤ n * t.val) (hR : n * t.val ≤ (k.val : ℝ) + 1)
    (ht : t = intervalGridVertex n l) :
    localIntervalCoord k t = 0 ∨ localIntervalCoord k t = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.zero_le k.val |>.trans_lt k.isLt))
  have h : (n : ℝ) * t.val = (l.val : ℝ) := by
    rw [ht]
    change (n : ℝ) * ((l.val : ℝ) / n) = (l.val : ℝ)
    field_simp
  rw [h] at hL hR
  have hL' : k.val ≤ l.val := Nat.cast_le.mp hL
  have hR' : l.val ≤ k.val + 1 := by exact_mod_cast hR
  rcases (show l.val = k.val ∨ l.val = k.val + 1 by omega) with he | he
  · left
    unfold localIntervalCoord
    rw [h, he, sub_self]
    exact projIcc_left _
  · right
    unfold localIntervalCoord
    rw [h, he, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
    exact projIcc_right _

theorem squareGridCellCoord_mem_boundary_of_gridline {n : ℕ} (k : CellIndex n)
    {z : Square} (hz : z ∈ squareGridCell k) (i : Fin 2) (l : Fin (n + 1))
    (hl : z i = intervalGridVertex n l) :
    squareGridCellCoord k z ∈ Cube.boundary (Fin 2) := by
  refine ⟨i, ?_⟩
  fin_cases i
  · exact localIntervalCoord_eq_zero_or_one_of_vertex k.1 l hz.1 hz.2.1 hl
  · exact localIntervalCoord_eq_zero_or_one_of_vertex k.2 l hz.2.2.1 hz.2.2.2 hl

private theorem localIntervalCoord_left {n : ℕ} (k : Fin n) {t : I}
    (hk : (k.val : ℝ) ≤ n * t.val) (ht : t = 0) :
    k.val = 0 ∧ localIntervalCoord k t = 0 := by
  subst t
  change (k.val : ℝ) ≤ (n : ℝ) * 0 at hk
  have he : k.val = 0 := by
    have hle : (k.val : ℝ) ≤ 0 := by simpa using hk
    exact_mod_cast le_antisymm hle (Nat.cast_nonneg k.val)
  refine ⟨he, ?_⟩
  unfold localIntervalCoord
  change projIcc 0 1 zero_le_one ((n : ℝ) * 0 - k.val) = 0
  rw [he, Nat.cast_zero, mul_zero, sub_zero]
  exact projIcc_left _

private theorem localIntervalCoord_right {n : ℕ} (k : Fin n) {t : I}
    (hk : n * t.val ≤ (k.val : ℝ) + 1) (ht : t = 1) :
    k.val + 1 = n ∧ localIntervalCoord k t = 1 := by
  subst t
  change (n : ℝ) * 1 ≤ (k.val : ℝ) + 1 at hk
  have hN : n ≤ k.val + 1 := by exact_mod_cast (show (n : ℝ) ≤ (k.val : ℝ) + 1 by simpa using hk)
  have he : k.val + 1 = n := le_antisymm k.isLt hN
  have he' : (n : ℝ) = (k.val : ℝ) + 1 := by exact_mod_cast he.symm
  refine ⟨he, ?_⟩
  unfold localIntervalCoord
  change projIcc 0 1 zero_le_one ((n : ℝ) * 1 - k.val) = 1
  rw [mul_one, he', add_sub_cancel_left]
  exact projIcc_right _

theorem squareGridCellCoord_outer_zero {n : ℕ} (k : CellIndex n)
    {z : Square} (hz : z ∈ squareGridCell k) (i : Fin 2) (hi : z i = 0) :
    (if i = 0 then k.1.val else k.2.val) = 0 ∧ squareGridCellCoord k z i = 0 := by
  fin_cases i
  · change k.1.val = 0 ∧ localIntervalCoord k.1 (z 0) = 0
    exact localIntervalCoord_left k.1 hz.1 hi
  · change k.2.val = 0 ∧ localIntervalCoord k.2 (z 1) = 0
    exact localIntervalCoord_left k.2 hz.2.2.1 hi

theorem squareGridCellCoord_outer_one {n : ℕ} (k : CellIndex n)
    {z : Square} (hz : z ∈ squareGridCell k) (i : Fin 2) (hi : z i = 1) :
    (if i = 0 then k.1.val else k.2.val) + 1 = n ∧ squareGridCellCoord k z i = 1 := by
  fin_cases i
  · change k.1.val + 1 = n ∧ localIntervalCoord k.1 (z 0) = 1
    exact localIntervalCoord_right k.1 hz.2.1 hi
  · change k.2.val + 1 = n ∧ localIntervalCoord k.2 (z 1) = 1
    exact localIntervalCoord_right k.2 hz.2.2.2 hi

theorem exists_squareGridCell (n : ℕ) (hn : 0 < n) (z : Square) :
    ∃ k : CellIndex n, z ∈ squareGridCell k := by
  obtain ⟨i, hi, hi'⟩ := exists_intervalGrid_cell hn (z 0)
  obtain ⟨j, hj, hj'⟩ := exists_intervalGrid_cell hn (z 1)
  exact ⟨(i, j), hi, hi', hj, hj'⟩

private theorem gridAdjacent_at_shared_point {n : ℕ} {k l : Fin n} {z : I}
    (h : k.val < l.val)
    (hk : (k.val : ℝ) ≤ n * z.val ∧ n * z.val ≤ (k.val : ℝ) + 1)
    (hl : (l.val : ℝ) ≤ n * z.val ∧ n * z.val ≤ (l.val : ℝ) + 1) :
    l.val = k.val + 1 ∧ localIntervalCoord k z = 1 ∧ localIntervalCoord l z = 0 := by
  have hL : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
  have hR : (l.val : ℝ) ≤ k.val + 1 := hl.1.trans hk.2
  have hEq : (l.val : ℝ) = k.val + 1 := le_antisymm hR hL
  have hZ : (n : ℝ) * z.val = l.val := le_antisymm (hk.2.trans hL) hl.1
  refine ⟨by exact_mod_cast hEq, ?_, ?_⟩
  · unfold localIntervalCoord
    rw [hZ, hEq, add_sub_cancel_left]
    exact projIcc_right _
  · unfold localIntervalCoord
    rw [hZ, sub_self]
    exact projIcc_left _

set_option maxHeartbeats 3900000 in
/-- Adjacent side agreement implies agreement at every intersection
of two closed grid cells. -/
private theorem gridCellSweeps_agree {n : ℕ} (H : CellIndex n → C(I × Square, M))
    (hHorizontal : ∀ i i' j : Fin n, i'.val = i.val + 1 → ∀ (t u : I),
      H (i, j) (t, ![1, u]) = H (i', j) (t, ![0, u]))
    (hVertical : ∀ i j j' : Fin n, j'.val = j.val + 1 → ∀ (t u : I),
      H (i, j) (t, ![u, 1]) = H (i, j') (t, ![u, 0]))
    (k l : CellIndex n) (t : I) {z : Square}
    (hk : z ∈ squareGridCell k) (hl : z ∈ squareGridCell l) :
    H k (t, squareGridCellCoord k z) = H l (t, squareGridCellCoord l z) := by
  have hRow (i i' j : Fin n)
      (hi : (i.val : ℝ) ≤ n * (z 0).val ∧ n * (z 0).val ≤ (i.val : ℝ) + 1)
      (hi' : (i'.val : ℝ) ≤ n * (z 0).val ∧ n * (z 0).val ≤ (i'.val : ℝ) + 1) :
      H (i, j) (t, squareGridCellCoord (i, j) z) = H (i', j) (t, squareGridCellCoord (i', j) z) := by
    have hStep (p q : Fin n) (hpq : p.val < q.val)
        (hp : (p.val : ℝ) ≤ n * (z 0).val ∧ n * (z 0).val ≤ (p.val : ℝ) + 1)
        (hq : (q.val : ℝ) ≤ n * (z 0).val ∧ n * (z 0).val ≤ (q.val : ℝ) + 1) :
        H (p, j) (t, squareGridCellCoord (p, j) z) = H (q, j) (t, squareGridCellCoord (q, j) z) := by
      obtain ⟨hAdj, hEnd, hBegin⟩ := gridAdjacent_at_shared_point hpq hp hq
      simp only [squareGridCellCoord, hEnd, hBegin]
      exact hHorizontal p q j hAdj t (localIntervalCoord j (z 1))
    rcases lt_trichotomy i.val i'.val with h | h | h
    · exact hStep i i' h hi hi'
    · cases Fin.ext h
      rfl
    · exact (hStep i' i h hi' hi).symm
  have hColumn (i j j' : Fin n)
      (hj : (j.val : ℝ) ≤ n * (z 1).val ∧ n * (z 1).val ≤ (j.val : ℝ) + 1)
      (hj' : (j'.val : ℝ) ≤ n * (z 1).val ∧ n * (z 1).val ≤ (j'.val : ℝ) + 1) :
      H (i, j) (t, squareGridCellCoord (i, j) z) = H (i, j') (t, squareGridCellCoord (i, j') z) := by
    have hStep (p q : Fin n) (hpq : p.val < q.val)
        (hp : (p.val : ℝ) ≤ n * (z 1).val ∧ n * (z 1).val ≤ (p.val : ℝ) + 1)
        (hq : (q.val : ℝ) ≤ n * (z 1).val ∧ n * (z 1).val ≤ (q.val : ℝ) + 1) :
        H (i, p) (t, squareGridCellCoord (i, p) z) = H (i, q) (t, squareGridCellCoord (i, q) z) := by
      obtain ⟨hAdj, hEnd, hBegin⟩ := gridAdjacent_at_shared_point hpq hp hq
      simp only [squareGridCellCoord, hEnd, hBegin]
      exact hVertical i p q hAdj t (localIntervalCoord i (z 0))
    rcases lt_trichotomy j.val j'.val with h | h | h
    · exact hStep j j' h hj hj'
    · cases Fin.ext h
      rfl
    · exact (hStep j' j h hj' hj).symm
  exact (hRow k.1 l.1 k.2 ⟨hk.1, hk.2.1⟩ ⟨hl.1, hl.2.1⟩).trans
    (hColumn l.1 k.2 l.2 hk.2.2 hl.2.2)

set_option maxHeartbeats 3700000 in
/-- Continuous homotopies on the cells glue over a uniform grid when
they agree on adjacent sides. -/
theorem exists_squareGrid_glued_sweep {n : ℕ} (hn : 0 < n) (H : CellIndex n → C(I × Square, M))
    (hHorizontal : ∀ i i' j : Fin n, i'.val = i.val + 1 → ∀ (t u : I),
      H (i, j) (t, ![1, u]) = H (i', j) (t, ![0, u]))
    (hVertical : ∀ i j j' : Fin n, j'.val = j.val + 1 → ∀ (t u : I),
      H (i, j) (t, ![u, 1]) = H (i, j') (t, ![u, 0])) :
    ∃ G : C(I × Square, M), ∀ (k : CellIndex n) (t : I) (z : Square),
      G (t, squareGridCellMap k z) = H k (t, z) := by
  classical
  choose k hk using exists_squareGridCell n hn
  let G (z : I × Square) := H (k z.2) (z.1, squareGridCellCoord (k z.2) z.2)
  have hEq (p : CellIndex n) (z : I × Square) (hz : z.2 ∈ squareGridCell p) :
      G z = H p (z.1, squareGridCellCoord p z.2) :=
    gridCellSweeps_agree H hHorizontal hVertical _ _ _ (hk z.2) hz
  let S (p : CellIndex n) : Set (I × Square) := Prod.snd ⁻¹' squareGridCell p
  have hS (p : CellIndex n) : IsClosed (S p) := by
    have hCoord (i : Fin 2) : Continuous (fun z : I × Square => (n : ℝ) * (z.2 i).val) :=
      continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
    exact (isClosed_le continuous_const (hCoord 0)).inter ((isClosed_le (hCoord 0) continuous_const).inter
      ((isClosed_le continuous_const (hCoord 1)).inter (isClosed_le (hCoord 1) continuous_const)))
  have hGS (p : CellIndex n) : ContinuousOn G (S p) :=
    ((H p).continuous.comp (continuous_fst.prodMk ((continuous_squareGridCellCoord p).comp continuous_snd))).continuousOn.congr
      (fun z hz => hEq p z hz)
  have hAll : (⋃ p, S p) = Set.univ :=
    eq_univ_of_forall fun z => mem_iUnion.mpr ⟨k z.2, hk z.2⟩
  have hG : Continuous G := (locallyFinite_of_finite S).continuous hAll hS hGS
  refine ⟨⟨G, hG⟩, ?_⟩
  intro p t z
  change G (t, squareGridCellMap p z) = _
  rw [hEq p (t, squareGridCellMap p z) (squareGridCellMap_mem p z), squareGridCellCoord_map]

end

end Uniruledness.AbelianCover

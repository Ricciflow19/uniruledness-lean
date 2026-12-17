import Uniruledness.AbelianCover.BilinearPatchContraction
import Uniruledness.AbelianCover.DyadicCubeSubdivision

/-! Contract the edges of a Euclidean square grid after mapping it to
a simply connected space. A cell of the final square depends only on
its four Euclidean vertex values. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped Topology.Homotopy unitInterval

noncomputable section

private abbrev Square := Fin 2 → I
private abbrev CellIndex (n : ℕ) := Fin n × Fin n
private abbrev VertexData (n : ℕ) (E : Type*) := Fin (n + 1) × Fin (n + 1) → E

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [SimplyConnectedSpace M]

private def lowerLeft {n : ℕ} (k : CellIndex n) : Fin (n + 1) × Fin (n + 1) :=
  (k.1.castSucc, k.2.castSucc)

private def upperLeft {n : ℕ} (k : CellIndex n) : Fin (n + 1) × Fin (n + 1) :=
  (k.1.castSucc, k.2.succ)

private def lowerRight {n : ℕ} (k : CellIndex n) : Fin (n + 1) × Fin (n + 1) :=
  (k.1.succ, k.2.castSucc)

private def upperRight {n : ℕ} (k : CellIndex n) : Fin (n + 1) × Fin (n + 1) :=
  (k.1.succ, k.2.succ)

/-- A grid in the retraction domain with admissible cells. -/
def SquareGridAdmissible {n : ℕ} (U : Set E) (v : VertexData n E) : Prop :=
  ∀ z : I × I, squareGridInterpolate n v z ∈ U

private theorem SquareGridAdmissible.patch {n : ℕ} {U : Set E} {v : VertexData n E}
    (hv : SquareGridAdmissible U v) (k : CellIndex n) :
    BilinearPatchAdmissible U (v (lowerLeft k)) (v (upperLeft k)) (v (lowerRight k)) (v (upperRight k)) := by
  intro z
  exact (squareGridInterpolate_cell_eq v k.1 k.2 z) ▸ hv (intervalGridCell k.1 z.1, intervalGridCell k.2 z.2)

/-- The map of a square grid under a Euclidean neighborhood retraction. -/
def retractedGridLoop {n : ℕ} (hn : 0 < n) {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    (v : VertexData n E) (hU : SquareGridAdmissible U v) (w : E)
    (hwV : ∀ k, squareGridBoundaryVertex k → v k = w) :
    GenLoop (Fin 2) M (r w) :=
  ⟨⟨fun z => r (squareGridInterpolate n v (z 0, z 1)),
    hr.comp_continuous ((continuous_squareGridInterpolate n v).comp ((continuous_apply 0).prodMk (continuous_apply 1)))
      (fun z => hU (z 0, z 1))⟩, fun z hz => by
    change r (squareGridInterpolate n v (z 0, z 1)) = r w
    apply congrArg r
    apply squareGridInterpolate_eq_of_boundary hn v w hwV
    obtain ⟨i, hi⟩ := hz
    fin_cases i
    · exact hi.imp id Or.inl
    · exact Or.inr (Or.inr hi)⟩

private def retractedGridCellHomotopy {n : ℕ} {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) {v : VertexData n E} (hU : SquareGridAdmissible U v) (k : CellIndex n) :
    C(I × Square, M) :=
  (retractedPatchHomotopy r hr hw (hU.patch k)).toContinuousMap

private theorem retractedGridCellHomotopy_side {n : ℕ} {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) {v : VertexData n E} (hU : SquareGridAdmissible U v)
    (k : CellIndex n) (side : PatchSide) (t u : I) :
    retractedGridCellHomotopy r hr hw hU k (t, side.point u) =
      retractedPatchSideSweep r hr w
        (side.corners (v (lowerLeft k)) (v (upperLeft k)) (v (lowerRight k)) (v (upperRight k))).1
        (side.corners (v (lowerLeft k)) (v (upperLeft k)) (v (lowerRight k)) (v (upperRight k))).2 t u :=
  retractedPatchHomotopy_apply_side r hr hw (hU.patch k) side t u

private theorem retractedGridCellHomotopy_outer {n : ℕ} {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) {v : VertexData n E} (hU : SquareGridAdmissible U v)
    (hwV : ∀ k, squareGridBoundaryVertex k → v k = w)
    (k : CellIndex n) (t : I) {z : Square} (hk : z ∈ squareGridCell k) (hz : z ∈ Cube.boundary (Fin 2)) :
    retractedGridCellHomotopy r hr hw hU k (t, squareGridCellCoord k z) = r w := by
  have sideValue (s : PatchSide) (u : I)
      (hside : squareGridCellCoord k z = s.point u)
      (hcorners : s.corners (v (lowerLeft k)) (v (upperLeft k)) (v (lowerRight k)) (v (upperRight k)) = (w, w)) :
      retractedGridCellHomotopy r hr hw hU k (t, squareGridCellCoord k z) = r w := by
    rw [hside, retractedGridCellHomotopy_side, hcorners]
    exact retractedPatchSideSweep_apply_base r hr hw t u
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  · change z 0 = 0 ∨ z 0 = 1 at hi
    rcases hi with h | h
    · obtain ⟨hEdge, hSide⟩ := squareGridCellCoord_outer_zero k hk 0 h
      apply sideValue .left (squareGridCellCoord k z 1)
      · funext j
        fin_cases j
        · exact hSide
        · rfl
      · exact Prod.ext (hwV _ (Or.inl hEdge)) (hwV _ (Or.inl hEdge))
    · obtain ⟨hEdge, hSide⟩ := squareGridCellCoord_outer_one k hk 0 h
      apply sideValue .right (squareGridCellCoord k z 1)
      · funext j
        fin_cases j
        · exact hSide
        · rfl
      · exact Prod.ext (hwV _ (Or.inr (Or.inl hEdge))) (hwV _ (Or.inr (Or.inl hEdge)))
  · change z 1 = 0 ∨ z 1 = 1 at hi
    rcases hi with h | h
    · obtain ⟨hEdge, hSide⟩ := squareGridCellCoord_outer_zero k hk 1 h
      apply sideValue .bottom (squareGridCellCoord k z 0)
      · funext j
        fin_cases j
        · rfl
        · exact hSide
      · exact Prod.ext (hwV _ (Or.inr (Or.inr (Or.inl hEdge)))) (hwV _ (Or.inr (Or.inr (Or.inl hEdge))))
    · obtain ⟨hEdge, hSide⟩ := squareGridCellCoord_outer_one k hk 1 h
      apply sideValue .top (squareGridCellCoord k z 0)
      · funext j
        fin_cases j
        · rfl
        · exact hSide
      · exact Prod.ext (hwV _ (Or.inr (Or.inr (Or.inr hEdge)))) (hwV _ (Or.inr (Or.inr (Or.inr hEdge))))

set_option maxHeartbeats 5400000 in
/-- Contract the retracted grid around all its cells without changing
the boundary of the total square. Each resulting cell is one of the
based bilinear patches. -/
theorem exists_retractedGrid_cellContraction {n : ℕ} (hn : 0 < n) {U : Set E}
    (r : E → M) (hr : ContinuousOn r U) {w : E} (hw : w ∈ U)
    (v : VertexData n E) (hU : SquareGridAdmissible U v)
    (hwV : ∀ k, squareGridBoundaryVertex k → v k = w) :
    ∃ p : GenLoop (Fin 2) M (r w),
      (retractedGridLoop hn r hr v hU w hwV).val.HomotopicRel p.val (Cube.boundary (Fin 2)) ∧
      (∀ i : Fin 2, CubeAxisGridConstant p.val i n (r w)) ∧
      ∀ (k : CellIndex n) (z : Square),
        p (squareGridCellMap k z) = retractedPatchLoop r hr hw (hU.patch k) z := by
  let H := retractedGridCellHomotopy r hr hw hU
  have hH (i i' j : Fin n) (h : i'.val = i.val + 1) (t u : I) :
      H (i, j) (t, ![1, u]) = H (i', j) (t, ![0, u]) := by
    have he : i.succ = i'.castSucc := Fin.ext h.symm
    change H (i, j) (t, PatchSide.right.point u) = H (i', j) (t, PatchSide.left.point u)
    dsimp only [H]
    rw [retractedGridCellHomotopy_side, retractedGridCellHomotopy_side]
    simp only [PatchSide.corners, lowerLeft, upperLeft, lowerRight, upperRight, he]
  have hV (i j j' : Fin n) (h : j'.val = j.val + 1) (t u : I) :
      H (i, j) (t, ![u, 1]) = H (i, j') (t, ![u, 0]) := by
    have he : j.succ = j'.castSucc := Fin.ext h.symm
    change H (i, j) (t, PatchSide.top.point u) = H (i, j') (t, PatchSide.bottom.point u)
    dsimp only [H]
    rw [retractedGridCellHomotopy_side, retractedGridCellHomotopy_side]
    simp only [PatchSide.corners, lowerLeft, upperLeft, lowerRight, upperRight, he]
  obtain ⟨G, hG⟩ := exists_squareGrid_glued_sweep hn H hH hV
  have hAt (k : CellIndex n) (t : I) {z : Square} (hk : z ∈ squareGridCell k) :
      G (t, z) = H k (t, squareGridCellCoord k z) :=
    (congrArg (fun y => G (t, y)) (squareGridCellMap_coord k hk)).symm.trans (hG k t _)
  have hG0 (z : Square) : G (0, z) = retractedGridLoop hn r hr v hU w hwV z := by
    obtain ⟨k, hk⟩ := exists_squareGridCell n hn z
    rw [hAt k 0 hk]
    calc
      H k (0, squareGridCellCoord k z) =
          retractedBilinearPatch r hr (hU.patch k) (squareGridCellCoord k z) :=
        (retractedPatchHomotopy r hr hw (hU.patch k)).apply_zero _
      _ = r (squareGridInterpolate n v
          (squareGridCellMap k (squareGridCellCoord k z) 0, squareGridCellMap k (squareGridCellCoord k z) 1)) := by
        change r (bilinearSquarePatch _ _ _ _ _) = r (squareGridInterpolate n v
          (intervalGridCell k.1 (squareGridCellCoord k z 0), intervalGridCell k.2 (squareGridCellCoord k z 1)))
        exact congrArg r (squareGridInterpolate_cell_eq v k.1 k.2 (_, _)).symm
      _ = _ := by rw [squareGridCellMap_coord k hk]; rfl
  have hOuter (t : I) (z : Square) (hz : z ∈ Cube.boundary (Fin 2)) : G (t, z) = r w := by
    obtain ⟨k, hk⟩ := exists_squareGridCell n hn z
    rw [hAt k t hk]
    exact retractedGridCellHomotopy_outer r hr hw hU hwV k t hk hz
  let p : GenLoop (Fin 2) M (r w) :=
    ⟨G.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩, hOuter 1⟩
  have hCell (k : CellIndex n) (z : Square) :
      p (squareGridCellMap k z) = retractedPatchLoop r hr hw (hU.patch k) z := by
    change G (1, squareGridCellMap k z) = _
    rw [hG k 1 z]
    exact (retractedPatchHomotopy r hr hw (hU.patch k)).apply_one z
  refine ⟨p, ⟨{ toFun := G
                continuous_toFun := G.continuous
                map_zero_left := hG0
                map_one_left := fun _ => rfl
                prop' := fun t z hz => (hOuter t z hz).trans ((retractedGridLoop hn r hr v hU w hwV).property z hz).symm }⟩,
    ?_, hCell⟩
  intro i l z hz
  obtain ⟨k, hk⟩ := exists_squareGridCell n hn z
  have hb := squareGridCellCoord_mem_boundary_of_gridline k hk i l hz
  change p z = _
  calc
    p z = p (squareGridCellMap k (squareGridCellCoord k z)) :=
      congrArg (fun y => p y) (squareGridCellMap_coord k hk).symm
    _ = _ := (hCell k _).trans ((retractedPatchLoop r hr hw (hU.patch k)).property _ hb)

private def patchClass {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) (a b c d : E) : HomotopyGroup (Fin 2) M (r w) := by
  classical
  exact if h : BilinearPatchAdmissible U a b c d then (Quotient.mk'' (retractedPatchLoop r hr hw h) : HomotopyGroup (Fin 2) M (r w)) else 1

/-- The finite set of based patch classes available from a fixed
collection of vertices. -/
def retractedPatchClasses {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) (T : Finset E) : Set (HomotopyGroup (Fin 2) M (r w)) :=
  Set.range (fun a : {v // v ∈ T} × {v // v ∈ T} × {v // v ∈ T} × {v // v ∈ T} =>
    patchClass r hr hw a.1.val a.2.1.val a.2.2.1.val a.2.2.2.val)

theorem retractedPatchClasses_finite {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) (T : Finset E) :
    (retractedPatchClasses r hr hw T).Finite :=
  Set.finite_range _

/-- A retracted dyadic grid with its vertices in a fixed finite set
represents a product of the corresponding patch classes. -/
theorem retractedGrid_dyadicClass_mem {U : Set E} (r : E → M) (hr : ContinuousOn r U)
    {w : E} (hw : w ∈ U) (T : Finset E) (m : ℕ)
    (v : VertexData (2 ^ m) E) (hU : SquareGridAdmissible U v) (hv : ∀ k, v k ∈ T)
    (hwV : ∀ k, squareGridBoundaryVertex k → v k = w) :
    (Quotient.mk'' (retractedGridLoop (pow_pos (by decide : 0 < 2) m) r hr v hU w hwV) :
      HomotopyGroup (Fin 2) M (r w)) ∈ Subgroup.closure (retractedPatchClasses r hr hw T) := by
  let hn : 0 < (2 : ℕ) ^ m := pow_pos (by decide) m
  let G := Subgroup.closure (retractedPatchClasses r hr hw T)
  obtain ⟨p, hHom, hGrid, hPatch⟩ := exists_retractedGrid_cellContraction hn r hr hw v hU hwV
  have he : (Quotient.mk'' (retractedGridLoop hn r hr v hU w hwV) : HomotopyGroup (Fin 2) M (r w)) =
      Quotient.mk'' p := Quotient.sound hHom
  change (Quotient.mk'' (retractedGridLoop hn r hr v hU w hwV) : HomotopyGroup (Fin 2) M (r w)) ∈ G
  apply (congrArg (fun q : HomotopyGroup (Fin 2) M (r w) => q ∈ G) he).mpr
  apply genLoop_squareClass_mem_subgroup_of_dyadic_grid G m p (hGrid 0) (hGrid 1)
  intro i j
  have hc : genLoopSquareGridCell p i j (hGrid 0) (hGrid 1) = retractedPatchLoop r hr hw (hU.patch (i, j)) := by
    apply Subtype.ext
    ext z
    exact (genLoopSquareGridCell_apply p i j (hGrid 0) (hGrid 1) z).trans (hPatch _ z)
  rw [hc]
  apply Subgroup.subset_closure
  let k : CellIndex (2 ^ m) := (i, j)
  refine ⟨(⟨v (lowerLeft k), hv _⟩, ⟨v (upperLeft k), hv _⟩, ⟨v (lowerRight k), hv _⟩,
    ⟨v (upperRight k), hv _⟩), ?_⟩
  change patchClass r hr hw (v (lowerLeft k)) (v (upperLeft k)) (v (lowerRight k)) (v (upperRight k)) =
    Quotient.mk'' (retractedPatchLoop r hr hw (hU.patch k))
  classical
  exact dite_eq_left (hU.patch k)

end

end Uniruledness.AbelianCover

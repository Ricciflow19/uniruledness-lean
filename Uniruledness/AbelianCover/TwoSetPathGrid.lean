import Uniruledness.AbelianCover.PerturbedPathGrid

/-! A grid for a homotopy in two open sets, keeping the cells of the
first set fixed and moving the remaining edges into their overlap. -/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

set_option maxHeartbeats 16000000 in
/-- Refine a square map for a two-set open cover. If its boundary lies
in the left set, the grid can be moved into that set while keeping
each edge incident to a left cell and the entire boundary fixed. -/
theorem twoSetPathGrid_exists {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hCover : U ∪ V = univ)
    (hUP : IsPathConnected U) (hUV : IsPathConnected (U ∩ V))
    (H : C(I × I, X)) (hBoundary : ∀ v, squareBoundary v → H v ∈ U) :
    let A : Bool → Set X := fun b => if b then V else U
    ∃ grid : PerturbedPathGrid U A H,
      (∀ i j, grid.cell i j = false →
        MapsTo H (Icc (grid.t i) (grid.t (i + 1)) ×ˢ Icc (grid.t j) (grid.t (j + 1))) U ∧
        ∀ s : I,
          (grid.horizontal i j s).1 = H (grid.t i, Icc.convexComb (grid.t j) (grid.t (j + 1)) s) ∧
          (grid.vertical i (j + 1) s).1 = H (Icc.convexComb (grid.t i) (grid.t (i + 1)) s, grid.t (j + 1)) ∧
          (grid.horizontal (i + 1) j s).1 = H (grid.t (i + 1), Icc.convexComb (grid.t j) (grid.t (j + 1)) s) ∧
          (grid.vertical i j s).1 = H (Icc.convexComb (grid.t i) (grid.t (i + 1)) s, grid.t j)) := by
  classical
  let A : Bool → Set X := fun b => if b then V else U
  have hOpen (b : Bool) : IsOpen (A b) := by
    cases b
    · exact hU
    · exact hV
  have hAll : univ ⊆ ⋃ b, H ⁻¹' A b := by
    intro v _
    have hv : H v ∈ U ∪ V := hCover.symm ▸ mem_univ _
    exact hv.elim (fun h => mem_iUnion.mpr ⟨false, h⟩) (fun h => mem_iUnion.mpr ⟨true, h⟩)
  obtain ⟨t, ht0, hMono, ⟨n, hn⟩, hCell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (fun b => (hOpen b).preimage H.continuous) hAll
  choose c hC using hCell
  let P (i j : ℕ) := H (t i, t j)
  let row (i : ℕ) : Path (H (t i, 0)) (H (t i, 1)) :=
    ⟨⟨fun s => H (t i, s), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩
  let col (j : ℕ) : Path (H (0, t j)) (H (1, t j)) :=
    ⟨⟨fun s => H (s, t j), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
  let hor (i j : ℕ) : Path (P i j) (P i (j + 1)) := (row i).subpath (t j) (t (j + 1))
  let ver (i j : ℕ) : Path (P i j) (P (i + 1) j) := (col j).subpath (t i) (t (i + 1))
  let OH (i j : ℕ) := A (c i.pred j) ∩ A (c i j)
  let OV (i j : ℕ) := A (c i j.pred) ∩ A (c i j)
  have hPred (k : ℕ) : t k ∈ Icc (t k.pred) (t (k.pred + 1)) := by
    cases k
    · exact ⟨le_rfl, hMono (by decide : 0 ≤ 1)⟩
    · exact ⟨hMono (Nat.le_succ _), le_rfl⟩
  have hNow (k : ℕ) : t k ∈ Icc (t k) (t (k + 1)) := ⟨le_rfl, hMono (Nat.le_succ k)⟩
  have hSeg (k : ℕ) (s : I) : Icc.convexComb (t k) (t (k + 1)) s ∈ Icc (t k) (t (k + 1)) :=
    ⟨Icc.le_convexComb (hMono (Nat.le_succ k)) _, Icc.convexComb_le (hMono (Nat.le_succ k)) _⟩
  have hHor (i j : ℕ) (s : I) : hor i j s ∈ OH i j :=
    ⟨hC i.pred j ⟨hPred i, hSeg j s⟩, hC i j ⟨hNow i, hSeg j s⟩⟩
  have hVer (i j : ℕ) (s : I) : ver i j s ∈ OV i j :=
    ⟨hC i j.pred ⟨hSeg i s, hPred j⟩, hC i j ⟨hSeg i s, hNow j⟩⟩
  obtain ⟨o, ho⟩ := hUV.nonempty
  let d (i j : ℕ) : U := if h : P i j ∈ U then ⟨P i j, h⟩ else ⟨o, ho.1⟩
  have hdEq (i j : ℕ) (h : P i j ∈ U) : (d i j).1 = P i j := by simp [d, h]
  have hdKeep (i j : ℕ) (h : squareBoundary (t i, t j)) : (d i j).1 = P i j :=
    hdEq i j (hBoundary _ h)
  have hdMem (i j : ℕ) {b : Bool} (hp : P i j ∈ A b) : (d i j).1 ∈ A b := by
    by_cases h : P i j ∈ U
    · rw [hdEq i j h]
      exact hp
    · cases b
      · exact (h hp).elim
      · simpa [d, h, A] using ho.2
  have hInter (b b' : Bool) : IsPathConnected (U ∩ (A b ∩ A b')) := by
    cases b <;> cases b' <;> simp only [A, Bool.false_eq_true, ↓reduceIte, inter_self, ← inter_assoc]
    · exact hUP
    · exact hUV
    · rw [inter_comm (U ∩ V) U, ← inter_assoc, inter_self]
      exact hUV
    · exact hUV
  let kH (i j : ℕ) := c i.pred j = false ∨ c i j = false ∨ intervalEndpoint (t i)
  let kV (i j : ℕ) := c i j.pred = false ∨ c i j = false ∨ intervalEndpoint (t j)
  have hHinto (i j : ℕ) (hk : kH i j) (s : I) : hor i j s ∈ U := by
    rcases hk with h | h | h
    · have hs : hor i j s ∈ A (c i.pred j) := (hHor i j s).1
      rwa [h] at hs
    · have hs : hor i j s ∈ A (c i j) := (hHor i j s).2
      rwa [h] at hs
    · exact hBoundary _ (.inl h)
  have hVinto (i j : ℕ) (hk : kV i j) (s : I) : ver i j s ∈ U := by
    rcases hk with h | h | h
    · have hs : ver i j s ∈ A (c i j.pred) := (hVer i j s).1
      rwa [h] at hs
    · have hs : ver i j s ∈ A (c i j) := (hVer i j s).2
      rwa [h] at hs
    · exact hBoundary _ (.inr h)
  have hxH (i j : ℕ) : (d i j).1 ∈ OH i j := by
    have hp : P i j ∈ OH i j := by simpa only [Path.source] using hHor i j 0
    exact ⟨hdMem i j hp.1, hdMem i j hp.2⟩
  have hyH (i j : ℕ) : (d i (j + 1)).1 ∈ OH i j := by
    have hp : P i (j + 1) ∈ OH i j := by simpa only [Path.target] using hHor i j 1
    exact ⟨hdMem i (j + 1) hp.1, hdMem i (j + 1) hp.2⟩
  have hxV (i j : ℕ) : (d i j).1 ∈ OV i j := by
    have hp : P i j ∈ OV i j := by simpa only [Path.source] using hVer i j 0
    exact ⟨hdMem i j hp.1, hdMem i j hp.2⟩
  have hyV (i j : ℕ) : (d (i + 1) j).1 ∈ OV i j := by
    have hp : P (i + 1) j ∈ OV i j := by simpa only [Path.target] using hVer i j 1
    exact ⟨hdMem (i + 1) j hp.1, hdMem (i + 1) j hp.2⟩
  have hEdgeH (i j : ℕ) := grid_edge_exists U (OH i j) (hInter _ _)
    (hor i j) (hHor i j) (d i j) (d i (j + 1)) (hxH i j) (hyH i j) (kH i j)
    (fun h => ⟨hdEq i j (by simpa only [Path.source] using hHinto i j h 0),
      hdEq i (j + 1) (by simpa only [Path.target] using hHinto i j h 1), hHinto i j h⟩)
  have hEdgeV (i j : ℕ) := grid_edge_exists U (OV i j) (hInter _ _)
    (ver i j) (hVer i j) (d i j) (d (i + 1) j) (hxV i j) (hyV i j) (kV i j)
    (fun h => ⟨hdEq i j (by simpa only [Path.source] using hVinto i j h 0),
      hdEq (i + 1) j (by simpa only [Path.target] using hVinto i j h 1), hVinto i j h⟩)
  choose HH hH using hEdgeH
  choose VV hV' using hEdgeV
  refine ⟨{
    t := t
    t_zero := ht0
    monotone := hMono
    lastIndex := n
    t_last := hn n le_rfl
    cell := c
    vertex := d
    vertex_boundary := hdKeep
    horizontal := HH
    vertical := VV
    cell_edges := ?_
    horizontal_boundary := fun i j hi s => (hH i j).2 (.inr (.inr hi)) s
    vertical_boundary := fun i j hj s => (hV' i j).2 (.inr (.inr hj)) s }, ?_⟩
  · intro i j s
    exact ⟨((hH i j).1 s).2, ((hV' i (j + 1)).1 s).1,
      ((hH (i + 1) j).1 s).1, ((hV' i j).1 s).2⟩
  · intro i j hij
    change c i j = false at hij
    have hMaps : MapsTo H (Icc (t i) (t (i + 1)) ×ˢ Icc (t j) (t (j + 1))) U := by
      intro z hz
      have hs : H z ∈ A (c i j) := hC i j hz
      rwa [hij] at hs
    refine ⟨hMaps, fun s => ⟨(hH i j).2 (.inr (.inl hij)) s, ?_, ?_,
      (hV' i j).2 (.inr (.inl hij)) s⟩⟩
    · exact (hV' i (j + 1)).2 (.inl (by simpa only [Nat.pred_succ] using hij)) s
    · exact (hH (i + 1) j).2 (.inl (by simpa only [Nat.pred_succ] using hij)) s

end

end Uniruledness.AbelianCover

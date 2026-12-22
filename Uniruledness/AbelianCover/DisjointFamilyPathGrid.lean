import Uniruledness.AbelianCover.PerturbedPathGrid

/-! A homotopy grid for one retained open set and an arbitrary disjoint
family of caps, keeping the retained cells fixed. -/

namespace Uniruledness.AbelianCover

open Function Set unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

set_option maxHeartbeats 16000000 in
/-- Refine a square map for an open cover by a retained set and
disjoint cap sets. Each edge that borders a retained cell and
every boundary edge remains fixed. -/
theorem disjointFamilyPathGrid_exists {ι : Type*} {U : Set X} (V : ι → Set X)
    (hU : IsOpen U) (hV : ∀ i, IsOpen (V i)) (hCover : U ∪ ⋃ i, V i = univ)
    (hUP : IsPathConnected U) (hUV : ∀ i, IsPathConnected (U ∩ V i))
    (hDisj : Pairwise (Disjoint on V))
    (H : C(I × I, X)) (hBoundary : ∀ v, squareBoundary v → H v ∈ U) :
    let A : Option ι → Set X := fun b => b.elim U V
    ∃ grid : PerturbedPathGrid U A H,
      (∀ i j, grid.cell i j = none →
        MapsTo H (Icc (grid.t i) (grid.t (i + 1)) ×ˢ Icc (grid.t j) (grid.t (j + 1))) U ∧
        ∀ s : I,
          (grid.horizontal i j s).1 = H (grid.t i, Icc.convexComb (grid.t j) (grid.t (j + 1)) s) ∧
          (grid.vertical i (j + 1) s).1 = H (Icc.convexComb (grid.t i) (grid.t (i + 1)) s, grid.t (j + 1)) ∧
          (grid.horizontal (i + 1) j s).1 = H (grid.t (i + 1), Icc.convexComb (grid.t j) (grid.t (j + 1)) s) ∧
          (grid.vertical i j s).1 = H (Icc.convexComb (grid.t i) (grid.t (i + 1)) s, grid.t j)) := by
  classical
  let A : Option ι → Set X := fun b => b.elim U V
  have hOpen (b : Option ι) : IsOpen (A b) := by
    cases b with
    | none => exact hU
    | some i => exact hV i
  have hAll : univ ⊆ ⋃ b, H ⁻¹' A b := by
    intro v _
    have hv : H v ∈ U ∪ ⋃ i, V i := hCover.symm ▸ mem_univ _
    rcases hv with h | h
    · exact mem_iUnion.mpr ⟨none, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨some i, hi⟩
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
  have hVertex (i j : ℕ) : ∃ d : U,
      (∀ b, P i j ∈ A b → d.val ∈ A b) ∧ (P i j ∈ U → d.val = P i j) := by
    by_cases h : P i j ∈ U
    · exact ⟨⟨P i j, h⟩, fun _ hp => hp, fun _ => rfl⟩
    · have hp : P i j ∈ U ∪ ⋃ k, V k := hCover.symm ▸ mem_univ _
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hp.resolve_left h)
      obtain ⟨o, ho⟩ := (hUV k).nonempty
      refine ⟨⟨o, ho.1⟩, ?_, fun hu => (h hu).elim⟩
      intro b hb
      cases b with
      | none => exact (h hb).elim
      | some k' =>
        have he : k = k' := by
          by_contra hne
          exact (disjoint_left.mp (hDisj hne)) hk hb
        subst k'
        exact ho.2
  choose d hdMem hdEq using hVertex
  have hdKeep (i j : ℕ) (h : squareBoundary (t i, t j)) : (d i j).1 = P i j :=
    hdEq i j (hBoundary _ h)
  have hInter (b b' : Option ι) (hNonempty : (A b ∩ A b').Nonempty) :
      IsPathConnected (U ∩ (A b ∩ A b')) := by
    cases b with
    | none =>
      cases b' with
      | none => simpa [A] using hUP
      | some k => simpa [A, ← inter_assoc] using hUV k
    | some k =>
      cases b' with
      | none => simpa [A, inter_comm, inter_left_comm, inter_assoc] using hUV k
      | some k' =>
        have he : k = k' := by
          by_contra hne
          obtain ⟨x, hx⟩ := hNonempty
          exact (disjoint_left.mp (hDisj hne)) hx.1 hx.2
        subst k'
        simpa [A] using hUV k
  let kH (i j : ℕ) := c i.pred j = none ∨ c i j = none ∨ intervalEndpoint (t i)
  let kV (i j : ℕ) := c i j.pred = none ∨ c i j = none ∨ intervalEndpoint (t j)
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
    exact ⟨hdMem i j _ hp.1, hdMem i j _ hp.2⟩
  have hyH (i j : ℕ) : (d i (j + 1)).1 ∈ OH i j := by
    have hp : P i (j + 1) ∈ OH i j := by simpa only [Path.target] using hHor i j 1
    exact ⟨hdMem i (j + 1) _ hp.1, hdMem i (j + 1) _ hp.2⟩
  have hxV (i j : ℕ) : (d i j).1 ∈ OV i j := by
    have hp : P i j ∈ OV i j := by simpa only [Path.source] using hVer i j 0
    exact ⟨hdMem i j _ hp.1, hdMem i j _ hp.2⟩
  have hyV (i j : ℕ) : (d (i + 1) j).1 ∈ OV i j := by
    have hp : P (i + 1) j ∈ OV i j := by simpa only [Path.target] using hVer i j 1
    exact ⟨hdMem (i + 1) j _ hp.1, hdMem (i + 1) j _ hp.2⟩
  have hEdgeH (i j : ℕ) := grid_edge_exists U (OH i j) (hInter _ _ ⟨hor i j 0, hHor i j 0⟩)
    (hor i j) (hHor i j) (d i j) (d i (j + 1)) (hxH i j) (hyH i j) (kH i j)
    (fun h => ⟨hdEq i j (by simpa only [Path.source] using hHinto i j h 0),
      hdEq i (j + 1) (by simpa only [Path.target] using hHinto i j h 1), hHinto i j h⟩)
  have hEdgeV (i j : ℕ) := grid_edge_exists U (OV i j) (hInter _ _ ⟨ver i j 0, hVer i j 0⟩)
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
    change c i j = none at hij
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

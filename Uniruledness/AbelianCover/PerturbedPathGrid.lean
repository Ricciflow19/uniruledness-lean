import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath

/-!
# Perturbing a homotopy grid into a dense subset
-/

namespace Uniruledness.AbelianCover

open Set unitInterval

noncomputable section

variable {X : Type*} [TopologicalSpace X]

def intervalEndpoint (t : I) : Prop := t = 0 ∨ t = 1

def squareBoundary (v : I × I) : Prop := intervalEndpoint v.1 ∨ intervalEndpoint v.2

/-- Paths on a square grid, retaining the original map on its boundary
and lying in a chosen chart on the four edges of each cell. -/
structure PerturbedPathGrid {ι : Type*} (D : Set X) (U : ι → Set X) (H : C(I × I, X)) where
  t : ℕ → I
  t_zero : t 0 = 0
  monotone : Monotone t
  lastIndex : ℕ
  t_last : t lastIndex = 1
  cell : ℕ → ℕ → ι
  vertex : ℕ → ℕ → D
  vertex_boundary : ∀ i j, squareBoundary (t i, t j) → (vertex i j).val = H (t i, t j)
  horizontal : ∀ i j, Path (vertex i j) (vertex i (j + 1))
  vertical : ∀ i j, Path (vertex i j) (vertex (i + 1) j)
  cell_edges : ∀ i j s,
    (horizontal i j s).val ∈ U (cell i j) ∧
    (vertical i (j + 1) s).val ∈ U (cell i j) ∧
    (horizontal (i + 1) j s).val ∈ U (cell i j) ∧
    (vertical i j s).val ∈ U (cell i j)
  horizontal_boundary : ∀ i j, intervalEndpoint (t i) → ∀ s,
    (horizontal i j s).val = H (t i, Icc.convexComb (t j) (t (j + 1)) s)
  vertical_boundary : ∀ i j, intervalEndpoint (t j) → ∀ s,
    (vertical i j s).val = H (Icc.convexComb (t i) (t (i + 1)) s, t j)

/-- Choose a replacement edge in the chosen subset and chart,
keeping the original edge when requested. -/
theorem grid_edge_exists (D W : Set X) (hD : IsPathConnected (D ∩ W))
    {a b : X} (p : Path a b) (hp : ∀ s, p s ∈ W)
    (x y : D) (hx : x.val ∈ W) (hy : y.val ∈ W) (keep : Prop)
    (hKeep : keep → x.val = a ∧ y.val = b ∧ ∀ s, p s ∈ D) :
    ∃ q : Path x y, (∀ s, (q s).val ∈ W) ∧ (keep → ∀ s, (q s).val = p s) := by
  classical
  by_cases hk : keep
  · obtain ⟨hA, hB, hpD⟩ := hKeep hk
    have hAd : a ∈ D := by simpa only [p.source] using hpD 0
    have hBd : b ∈ D := by simpa only [p.target] using hpD 1
    let q : Path (⟨a, hAd⟩ : D) ⟨b, hBd⟩ :=
      ⟨⟨fun s => ⟨p s, hpD s⟩, p.continuous.subtype_mk hpD⟩, Subtype.ext p.source, Subtype.ext p.target⟩
    exact ⟨q.cast (Subtype.ext hA) (Subtype.ext hB), hp, fun _ _ => rfl⟩
  · let p' := hD.joinedIn x.val ⟨x.property, hx⟩ y.val ⟨y.property, hy⟩
    let q : Path x y :=
      ⟨⟨fun s => ⟨p'.somePath s, (p'.somePath_mem s).1⟩,
        p'.somePath.continuous.subtype_mk _⟩, Subtype.ext p'.somePath.source, Subtype.ext p'.somePath.target⟩
    exact ⟨q, fun s => (p'.somePath_mem s).2, fun h => (hk h).elim⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 26500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A square map with boundary in a dense subset admits a grid of paths
in the subset. The boundary is kept fixed and each cell uses one of the
chosen open sets. -/
theorem perturbedPathGrid_exists [LocallyPathConnectedSpace X]
    (D : Set X) (hDense : Dense D)
    (hInter : ∀ W : Set X, IsOpen W → IsPathConnected W → IsPathConnected (D ∩ W))
    {ι : Type*} (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    (H : C(I × I, X)) (hBoundary : ∀ v, squareBoundary v → H v ∈ D) :
    Nonempty (PerturbedPathGrid D U H) := by
  classical
  let V (i : ι) := H ⁻¹' U i
  have hV : univ ⊆ ⋃ i, V i := by
    intro v _
    obtain ⟨i, hi⟩ := hCover (H v)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht₀, hMono, ⟨n, hn⟩, hCell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self (fun i => (hOpen i).preimage H.continuous) hV
  choose c hC using hCell
  let P (i j : ℕ) := H (t i, t j)
  let row (i : ℕ) : Path (H (t i, 0)) (H (t i, 1)) :=
    ⟨⟨fun s => H (t i, s), H.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩
  let col (j : ℕ) : Path (H (0, t j)) (H (1, t j)) :=
    ⟨⟨fun s => H (s, t j), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩
  let hor (i j : ℕ) : Path (P i j) (P i (j + 1)) := (row i).subpath (t j) (t (j + 1))
  let ver (i j : ℕ) : Path (P i j) (P (i + 1) j) := (col j).subpath (t i) (t (i + 1))
  let OH (i j : ℕ) := U (c i.pred j) ∩ U (c i j)
  let OV (i j : ℕ) := U (c i j.pred) ∩ U (c i j)
  have hPred (k : ℕ) : t k ∈ Icc (t k.pred) (t (k.pred + 1)) := by
    cases k with
    | zero => exact ⟨le_rfl, hMono (by decide : 0 ≤ 1)⟩
    | succ k => exact ⟨hMono (Nat.le_succ k), le_rfl⟩
  have hNow (k : ℕ) : t k ∈ Icc (t k) (t (k + 1)) := ⟨le_rfl, hMono (Nat.le_succ k)⟩
  have hHor (i j : ℕ) (s : I) : hor i j s ∈ OH i j := by
    have hm := mem_range_self s (f := hor i j)
    change hor i j s ∈ range ((row i).subpath (t j) (t (j + 1))) at hm
    rw [Path.range_subpath_of_le _ _ _ (hMono (Nat.le_succ j))] at hm
    obtain ⟨v, hv, he⟩ := hm
    exact he ▸ ⟨hC i.pred j ⟨hPred i, hv⟩, hC i j ⟨hNow i, hv⟩⟩
  have hVer (i j : ℕ) (s : I) : ver i j s ∈ OV i j := by
    have hm := mem_range_self s (f := ver i j)
    change ver i j s ∈ range ((col j).subpath (t i) (t (i + 1))) at hm
    rw [Path.range_subpath_of_le _ _ _ (hMono (Nat.le_succ i))] at hm
    obtain ⟨v, hv, he⟩ := hm
    exact he ▸ ⟨hC i j.pred ⟨hv, hPred j⟩, hC i j ⟨hv, hNow j⟩⟩
  let WH (i j : ℕ) := pathComponentIn (OH i j) (P i j)
  let WV (i j : ℕ) := pathComponentIn (OV i j) (P i j)
  have hSourceH (i j : ℕ) : P i j ∈ OH i j := by simpa only [Path.source] using hHor i j 0
  have hSourceV (i j : ℕ) : P i j ∈ OV i j := by simpa only [Path.source] using hVer i j 0
  have hWH (i j : ℕ) : IsOpen (WH i j) := ((hOpen _).inter (hOpen _)).pathComponentIn _
  have hWV (i j : ℕ) : IsOpen (WV i j) := ((hOpen _).inter (hOpen _)).pathComponentIn _
  have hInComponent {a b : X} {S : Set X} (p : Path a b) (hp : ∀ s, p s ∈ S) (s : I) :
      p s ∈ pathComponentIn S a :=
    ⟨(p.subpath 0 s).cast p.source.symm rfl, fun v => hp (Icc.convexComb 0 s v)⟩
  have hPathH (i j : ℕ) (s : I) : hor i j s ∈ WH i j := hInComponent _ (hHor i j) s
  have hPathV (i j : ℕ) (s : I) : ver i j s ∈ WV i j := hInComponent _ (hVer i j) s
  let W (i j : ℕ) := (WH i j ∩ WV i j) ∩ (WH i j.pred ∩ WV i.pred j)
  have hIncomingH (i j : ℕ) : P i j ∈ WH i j.pred := by
    cases j with
    | zero => exact mem_pathComponentIn_self (hSourceH i 0)
    | succ j => simpa only [Nat.pred_succ, Path.target] using hPathH i j 1
  have hIncomingV (i j : ℕ) : P i j ∈ WV i.pred j := by
    cases i with
    | zero => exact mem_pathComponentIn_self (hSourceV 0 j)
    | succ i => simpa only [Nat.pred_succ, Path.target] using hPathV i j 1
  have hMem (i j : ℕ) : P i j ∈ W i j :=
    ⟨⟨mem_pathComponentIn_self (hSourceH i j), mem_pathComponentIn_self (hSourceV i j)⟩,
      hIncomingH i j, hIncomingV i j⟩
  have hPick (i j : ℕ) : ∃ x : D, x.val ∈ W i j := by
    have hO : IsOpen (W i j) := ((hWH _ _).inter (hWV _ _)).inter ((hWH _ _).inter (hWV _ _))
    obtain ⟨x, hxW, hxD⟩ := hDense.inter_open_nonempty _ hO ⟨P i j, hMem i j⟩
    exact ⟨⟨x, hxD⟩, hxW⟩
  let d (i j : ℕ) : D := if h : squareBoundary (t i, t j) then
    ⟨P i j, hBoundary (t i, t j) h⟩ else (hPick i j).choose
  have hd (i j : ℕ) : (d i j).val ∈ W i j := by
    by_cases h : squareBoundary (t i, t j)
    · simpa only [d, dif_pos h] using hMem i j
    · simpa only [d, dif_neg h] using (hPick i j).choose_spec
  have hdB (i j : ℕ) (h : squareBoundary (t i, t j)) : (d i j).val = P i j := by
    simp only [d, dif_pos h]
  have hKeepH (i j : ℕ) (hi : intervalEndpoint (t i)) :
      (d i j).val = P i j ∧ (d i (j + 1)).val = P i (j + 1) ∧ ∀ s, hor i j s ∈ D := by
    refine ⟨hdB i j (.inl hi), hdB i (j + 1) (.inl hi), fun s => ?_⟩
    exact hBoundary _ (.inl hi)
  have hKeepV (i j : ℕ) (hj : intervalEndpoint (t j)) :
      (d i j).val = P i j ∧ (d (i + 1) j).val = P (i + 1) j ∧ ∀ s, ver i j s ∈ D := by
    refine ⟨hdB i j (.inr hj), hdB (i + 1) j (.inr hj), fun s => ?_⟩
    exact hBoundary _ (.inr hj)
  have hEdgeH (i j : ℕ) := grid_edge_exists D (WH i j)
    (hInter _ (hWH i j) (isPathConnected_pathComponentIn (hSourceH i j)))
    (hor i j) (hPathH i j) (d i j) (d i (j + 1)) (hd i j).1.1 (hd i (j + 1)).2.1
    (intervalEndpoint (t i)) (hKeepH i j)
  have hEdgeV (i j : ℕ) := grid_edge_exists D (WV i j)
    (hInter _ (hWV i j) (isPathConnected_pathComponentIn (hSourceV i j)))
    (ver i j) (hPathV i j) (d i j) (d (i + 1) j) (hd i j).1.2 (hd (i + 1) j).2.2
    (intervalEndpoint (t j)) (hKeepV i j)
  choose H' hH using hEdgeH
  choose V' hV' using hEdgeV
  exact ⟨{
    t := t, t_zero := ht₀, monotone := hMono, lastIndex := n, t_last := hn n le_rfl,
    cell := c, vertex := d, vertex_boundary := hdB, horizontal := H', vertical := V',
    cell_edges := fun i j s =>
      ⟨(pathComponentIn_subset ((hH i j).1 s)).2,
        (pathComponentIn_subset ((hV' i (j + 1)).1 s)).1,
        (pathComponentIn_subset ((hH (i + 1) j).1 s)).1,
        (pathComponentIn_subset ((hV' i j).1 s)).2⟩,
    horizontal_boundary := fun i j hi s => (hH i j).2 hi s,
    vertical_boundary := fun i j hj s => (hV' i j).2 hj s }⟩

end

end Uniruledness.AbelianCover

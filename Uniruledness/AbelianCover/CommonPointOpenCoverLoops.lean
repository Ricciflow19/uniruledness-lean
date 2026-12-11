import Uniruledness.AbelianCover.DenseChartFundamentalGroup

/-!
# Generating the fundamental group from an open cover with a common basepoint
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {X : Type*} [TopologicalSpace X]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If each segment of a based loop, closed with the designated paths
to its endpoints, belongs to a subgroup, then the loop followed by
the reverse final reference path belongs to that subgroup. -/
theorem basedPath_subdivision_transports_mem_subgroup {o : X} (p : Path o o)
    (t : ℕ → I) (n : ℕ) (hZero : t 0 = 0) (hn : t n = 1)
    (r : ∀ j, Path o (p (t j))) (hStart : ∀ s, r 0 s = o) (H : Subgroup (FundamentalGroup X o))
    (hCell : ∀ j < n, FundamentalGroup.fromPath
      (mk (((r j).trans (p.subpath (t j) (t (j + 1)))).trans (r (j + 1)).symm)) ∈ H) :
    FundamentalGroup.fromPath (mk (p.trans ((r n).cast rfl ((congrArg p hn).trans p.target).symm).symm)) ∈ H := by
  let a (j : ℕ) : Path o (p (t j)) := (p.subpath 0 (t j)).cast p.source.symm rfl
  let l (j : ℕ) : FundamentalGroup X o := FundamentalGroup.fromPath ((mk (a j)).trans (mk (r j)).symm)
  have hStep (j : ℕ) : l (j + 1) = FundamentalGroup.fromPath
      (mk (((r j).trans (p.subpath (t j) (t (j + 1)))).trans (r (j + 1)).symm)) * l j := by
    simp only [l, FundamentalGroup.mul_def]
    apply congrArg FundamentalGroup.fromPath
    simp only [mk_trans, mk_symm]
    have hPref : (mk (a j)).trans (mk (p.subpath (t j) (t (j + 1)))) = mk (a (j + 1)) := by
      simpa only [a, Path.cast_rfl_rfl] using
        pathQuotient_cast_subpath_trans p 0 (t j) (t (j + 1)) p.source.symm rfl rfl
    rw [← hPref]
    simp only [trans_assoc]
    congr 1
    rw [← trans_assoc, symm_trans, refl_trans]
  have hL0 : l 0 = 1 := by
    have hEq : a 0 = r 0 := by
      apply DFunLike.ext
      intro s
      rw [hStart]
      change p (Icc.convexComb 0 (t 0) s) = o
      rw [hZero, Icc.convexComb_eq, p.source]
    change FundamentalGroup.fromPath ((mk (a 0)).trans (mk (r 0)).symm) = 1
    rw [hEq, trans_symm]
    rfl
  have hAll (j : ℕ) (hj : j ≤ n) : l j ∈ H := by
    induction j with
    | zero => rw [hL0]; exact H.one_mem
    | succ j ih =>
      have hlt : j < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj
      rw [hStep]
      exact H.mul_mem (hCell j hlt) (ih (Nat.le_of_lt hlt))
  have hEnd : (a n).trans (r n).symm = p.trans ((r n).cast rfl ((congrArg p hn).trans p.target).symm).symm := by
    apply DFunLike.ext
    intro s
    simp only [Path.trans_apply]
    split_ifs
    · change p (Icc.convexComb 0 (t n) _) = p _
      rw [hn, Icc.convexComb_zero_one]
    · rfl
  have hL : l n = FundamentalGroup.fromPath (mk (p.trans ((r n).cast rfl ((congrArg p hn).trans p.target).symm).symm)) := by
    change FundamentalGroup.fromPath ((mk (a n)).trans (mk (r n)).symm) = _
    rw [← mk_symm, ← mk_trans, hEnd]
  rw [← hL]
  exact hAll n le_rfl

/-- Fundamental group elements represented by a loop in one of the
given sets, based at the common point. -/
def commonPointOpenCoverLoops {ι : Type*} (U : ι → Set X) (o : X) : Set (FundamentalGroup X o) :=
  {g | ∃ (i : ι) (p : Path o o), (∀ t, p t ∈ U i) ∧ g = FundamentalGroup.fromPath (mk p)}

set_option maxRecDepth 3072 in
set_option maxHeartbeats 22000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If every cover set contains the basepoint and all pairwise overlaps
are path connected, the loops in individual sets generate the whole group. -/
theorem fundamentalGroup_closure_eq_top_of_commonPoint_openCover {ι : Type*}
    (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    (hOverlap : ∀ i j, IsPathConnected (U i ∩ U j)) (o : X) (ho : ∀ i, o ∈ U i) :
    Subgroup.closure (commonPointOpenCoverLoops U o) = ⊤ := by
  classical
  let H := Subgroup.closure (commonPointOpenCoverLoops U o)
  apply top_le_iff.mp
  intro g _
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  change mk p = FundamentalGroup.toPath g at hp
  have hg : g = FundamentalGroup.fromPath (mk p) :=
    (congrArg (fun q : Path.Homotopic.Quotient o o => FundamentalGroup.fromPath q) hp).symm
  let A (i : ι) := p ⁻¹' U i
  have hA : univ ⊆ ⋃ i, A i := by
    intro s _
    obtain ⟨i, hi⟩ := hCover (p s)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, hZero, hMono, ⟨n, hLast⟩, hCells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (hOpen i).preimage p.continuous) hA
  choose k hk using hCells
  have hNow (j : ℕ) : p (t j) ∈ U (k j) := hk j ⟨le_rfl, hMono (Nat.le_succ j)⟩
  have hNext (j : ℕ) : p (t (j + 1)) ∈ U (k j) := hk j ⟨hMono (Nat.le_succ j), le_rfl⟩
  have hPrev (j : ℕ) : p (t j) ∈ U (k j.pred) := by
    cases j with
    | zero => exact hNow 0
    | succ j => exact hNext j
  let entry (j : ℕ) := (hOverlap (k j.pred) (k j)).joinedIn o ⟨ho _, ho _⟩ (p (t j)) ⟨hPrev j, hNow j⟩
  let r (j : ℕ) : Path o (p (t j)) := if h : p (t j) = o then (Path.refl o).cast rfl h
    else (entry j).somePath
  have hR (j : ℕ) (s : I) : r j s ∈ U (k j.pred) ∩ U (k j) := by
    by_cases h : p (t j) = o
    · simp only [r, dif_pos h, Path.cast_coe, Path.refl_apply]
      exact ⟨ho _, ho _⟩
    · simpa only [r, dif_neg h] using (entry j).somePath_mem s
  have hConstant (j : ℕ) (h : p (t j) = o) (s : I) : r j s = o := by
    simp only [r, dif_pos h, Path.cast_coe, Path.refl_apply]
  have hP (j : ℕ) (s : I) : p.subpath (t j) (t (j + 1)) s ∈ U (k j) := by
    have hRange := mem_range_self s (f := p.subpath (t j) (t (j + 1)))
    rw [Path.range_subpath_of_le _ _ _ (hMono (Nat.le_succ j))] at hRange
    rcases hRange with ⟨v, hv, he⟩
    rw [← he]
    exact hk j hv
  have hCell (j : ℕ) : FundamentalGroup.fromPath
      (mk (((r j).trans (p.subpath (t j) (t (j + 1)))).trans (r (j + 1)).symm)) ∈ H := by
    apply Subgroup.subset_closure
    refine ⟨k j, _, ?_, rfl⟩
    intro s
    rw [Path.trans_apply]
    split_ifs
    · rw [Path.trans_apply]
      split_ifs
      · exact (hR j _).2
      · exact hP j _
    · exact (hR (j + 1) (σ _)).1
  have hn : t n = 1 := hLast n le_rfl
  have hEnd : (r n).cast rfl ((congrArg p hn).trans p.target).symm = Path.refl o :=
    DFunLike.ext _ _ (hConstant n ((congrArg p hn).trans p.target))
  have hLoop := basedPath_subdivision_transports_mem_subgroup p t n hZero hn r
    (hConstant 0 ((congrArg p hZero).trans p.source)) H (fun j _ => hCell j)
  rw [hEnd, Path.refl_symm, mk_trans, mk_refl, trans_refl] at hLoop
  rwa [hg]

end

end Uniruledness.AbelianCover

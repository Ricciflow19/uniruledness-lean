import Uniruledness.AbelianCover.DenseChartFundamentalGroupKernel
import Uniruledness.AbelianCover.DisjointFamilyPathGrid
import Uniruledness.AbelianCover.MappedRectanglePaths

/-! The kernel of the fundamental group map when adjoining a
disjoint family of simply connected open caps. -/

namespace Uniruledness.AbelianCover

open Function Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private theorem trans_stays {U V : Set X} {a b c : U} (p : Path a b) (q : Path b c)
    (hp : ∀ s, (p s).1 ∈ V) (hq : ∀ s, (q s).1 ∈ V) (s : I) :
    ((p.trans q) s).1 ∈ V := by
  rw [Path.trans_apply]
  split_ifs <;> first | exact hp _ | exact hq _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the retained set and every overlap are path connected, adjoining
a disjoint family of simply connected caps kills precisely the normal
closure of all transported overlap loops. -/
theorem fundamentalGroup_map_ker_eq_normalClosure_of_disjoint_simplyConnected_caps
    {ι : Type*} {U : Set X} (V : ι → Set X) (hU : IsOpen U) (hV : ∀ i, IsOpen (V i))
    (hCover : U ∪ ⋃ i, V i = univ) (hUP : IsPathConnected U) (hUV : ∀ i, IsPathConnected (U ∩ V i))
    (hDisj : Pairwise (Disjoint on V)) (hVS : ∀ i, IsSimplyConnected (V i)) (o : U) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) o).ker =
      Subgroup.normalClosure (denseChartBasedLoops U V o) := by
  classical
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hUP
  let iU : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let N := Subgroup.normalClosure (denseChartBasedLoops U V o)
  change (FundamentalGroup.map iU o).ker = N
  apply le_antisymm
  · intro g hg
    let χ := QuotientGroup.mk' N
    let r (a : U) : Path o a := if h : a = o then (Path.refl o).cast rfl h
      else (PathConnectedSpace.joined o a).somePath
    have hr : r o = Path.refl o := by simp [r]
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    change mk p = FundamentalGroup.toPath g at hp
    have hG : g = FundamentalGroup.fromPath (mk p) :=
      (congrArg (fun q : Path.Homotopic.Quotient o o => FundamentalGroup.fromPath q) hp).symm
    have hMap : FundamentalGroup.map iU o g = 1 := hg
    rw [hG] at hMap
    have hNull : (p.map continuous_subtype_val).Homotopic (Path.refl o.val) := by
      apply eq.mp
      rw [mk_refl]
      exact congrArg FundamentalGroup.toPath hMap
    obtain ⟨F⟩ := hNull
    let H : C(I × I, X) := ⟨fun z => F z, F.continuous⟩
    have hBoundary (v : I × I) (hv : squareBoundary v) : H v ∈ U := by
      obtain ⟨s, t⟩ := v
      change (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1) at hv
      rcases hv with ((rfl | rfl) | (rfl | rfl))
      · have h := congrArg (fun q : Path o.1 o.1 => q t) F.eval_zero
        change H (0, t) = (p t).1 at h
        exact h.symm ▸ (p t).2
      · have h := congrArg (fun q : Path o.1 o.1 => q t) F.eval_one
        change H (1, t) = o.1 at h
        exact h.symm ▸ o.2
      · exact (F.source s).symm ▸ o.2
      · exact (F.target s).symm ▸ o.2
    obtain ⟨grid, hGrid⟩ := disjointFamilyPathGrid_exists V hU hV hCover hUP hUV hDisj H hBoundary
    apply (QuotientGroup.eq_one_iff _).mp
    rw [hG]
    apply fundamentalGroup_hom_eq_one_of_nullHomotopyGrid χ r hr p F grid
    intro i j
    apply perturbedPathGrid_cell_labels_of_perimeter grid χ r i j
    let a := grid.vertex i j
    let p₀ := (grid.horizontal i j).trans (grid.vertical i (j + 1))
    let q₀ := (grid.vertical i j).trans (grid.horizontal (i + 1) j)
    let γ := p₀.trans q₀.symm
    change χ (FundamentalGroup.fromPath (mk (((r a).trans γ).trans (r a).symm))) = 1
    by_cases hij : grid.cell i j = none
    · obtain ⟨hMaps, hEdges⟩ := hGrid i j hij
      have hpq : p₀.Homotopic q₀ := mappedRectangle_edgePaths_homotopic H
        (grid.monotone (Nat.le_succ i)) (grid.monotone (Nat.le_succ j)) hMaps
        (grid.horizontal i j) (grid.vertical i (j + 1)) (grid.vertical i j) (grid.horizontal (i + 1) j)
        (fun s => (hEdges s).1) (fun s => (hEdges s).2.1)
        (fun s => (hEdges s).2.2.2) (fun s => (hEdges s).2.2.1)
      have hγ : mk γ = refl a := by
        change mk (p₀.trans q₀.symm) = refl a
        rw [mk_trans, mk_symm, eq.mpr hpq, trans_symm]
      rw [mk_trans, mk_trans, mk_symm, hγ, trans_refl, trans_symm]
      exact map_one χ
    · obtain ⟨k, hi⟩ : ∃ k, grid.cell i j = some k := by
        cases hc : grid.cell i j with
        | none => exact (hij hc).elim
        | some k => exact ⟨k, rfl⟩
      have hEdge (s : I) :
          (grid.horizontal i j s).1 ∈ V k ∧ (grid.vertical i (j + 1) s).1 ∈ V k ∧
          (grid.horizontal (i + 1) j s).1 ∈ V k ∧ (grid.vertical i j s).1 ∈ V k := by
        simpa only [hi, Option.elim_some] using grid.cell_edges i j s
      have hP : ∀ s, (p₀ s).1 ∈ V k := trans_stays _ _ (fun s => (hEdge s).1) (fun s => (hEdge s).2.1)
      have hQ : ∀ s, (q₀ s).1 ∈ V k := trans_stays _ _ (fun s => (hEdge s).2.2.2) (fun s => (hEdge s).2.2.1)
      have hγ : ∀ s, (γ s).1 ∈ V k := trans_stays _ _ hP (fun s => hQ (σ s))
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨k, a, r a, γ, hγ, rfl⟩)
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, a, r, p, hp, rfl⟩
    exact denseChartBasedLoop_map_eq_one r p hp (hVS i)

end

end Uniruledness.AbelianCover

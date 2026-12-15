import Uniruledness.AbelianCover.CommonPointOpenCoverLoops
import Uniruledness.AbelianCover.ManifoldSimplyConnectedBasis
import Uniruledness.AbelianCover.SimplyConnectedChartCover
import Mathlib.GroupTheory.Finiteness
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.Metrizable.Uniformity

/-! A compact locally path-connected metric space with a simply
connected open cover has a finitely generated fundamental group. -/

namespace Uniruledness.AbelianCover

open Set Filter Metric unitInterval Path.Homotopic.Quotient

noncomputable section

section Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [LocallyPathConnectedSpace X]

private theorem exists_uniform_small_paths (R : ℝ) (hR : 0 < R) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∃ p : Path x y, ∀ t, dist (p t) x < R / 4 := by
  let C (x : X) := pathComponentIn (ball x (R / 8)) x
  have hxC (x : X) : x ∈ C x := mem_pathComponentIn_self (mem_ball_self (by positivity))
  have hOpen (x : X) : IsOpen (C x) := isOpen_ball.pathComponentIn _
  obtain ⟨δ, hδ, hSmall⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen
    (fun x _ => mem_iUnion.mpr ⟨x, hxC x⟩)
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hSmall x (mem_univ _)
  have hx := hz (mem_ball_self hδ)
  have hy := hz (show y ∈ ball x δ from by rw [mem_ball, dist_comm]; exact hxy)
  let p := (isPathConnected_pathComponentIn (mem_ball_self (by positivity : 0 < R / 8))).joinedIn x hx y hy
  refine ⟨p.somePath, fun t => ?_⟩
  have ht : dist (p.somePath t) z < R / 8 := pathComponentIn_subset (p.somePath_mem t)
  have hzx : dist z x < R / 8 := dist_comm x z ▸ pathComponentIn_subset hx
  linarith [dist_triangle (p.somePath t) z x]

omit [CompactSpace X] [LocallyPathConnectedSpace X] in
private theorem trans_dist_lt {a b c o : X} {s : ℝ}
    (p : Path a b) (q : Path b c)
    (hp : ∀ t, dist (p t) o < s) (hq : ∀ t, dist (q t) o < s) (t : I) :
    dist ((p.trans q) t) o < s := by
  rw [Path.trans_apply]
  split_ifs <;> first | exact hp _ | exact hq _

omit [CompactSpace X] [LocallyPathConnectedSpace X] in
private theorem pathTransport_eq_of_detour {o a b c d : X}
    (r : Path o a) (s : Path o b)
    (p : Path a c) (q : Path b d)
    (l : Path c d) (k : Path a b)
    (h : ((p.trans l).trans q.symm).Homotopic k) :
    FundamentalGroup.fromPath (mk ((((r.trans p).trans l)).trans (s.trans q).symm)) =
      FundamentalGroup.fromPath (mk ((r.trans k).trans s.symm)) := by
  apply congrArg FundamentalGroup.fromPath
  have hCast := eq.mpr h
  have hSymm : (s.trans q).symm = q.symm.trans s.symm := Path.trans_symm _ _
  simp only [hSymm, mk_trans]
  rw [← hCast]
  simp only [mk_trans, trans_assoc]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite metric net with short connecting paths gives finitely
many loops generating the fundamental group. -/
theorem fundamentalGroup_isMulFG_of_compact_chartCover [PathConnectedSpace X]
    {ι : Type*} (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ x : X, ∃ i, x ∈ U i) (hSimple : ∀ i, IsSimplyConnected (U i))
    (o : X) : IsMulFG (FundamentalGroup X o) := by
  classical
  obtain ⟨R, hR, hChart⟩ := lebesgue_number_lemma_of_metric isCompact_univ hOpen
    (fun x _ => mem_iUnion.mpr (hCover x))
  obtain ⟨δ, hδ, hShort⟩ := exists_uniform_small_paths (X := X) R hR
  let ε := min (δ / 8) (R / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : ε ≤ δ / 8 := min_le_left _ _
  have hεR : ε ≤ R / 8 := min_le_right _ _
  obtain ⟨S, _, hS, hNet⟩ := finite_cover_balls_of_compact (isCompact_univ : IsCompact (univ : Set X)) hε
  let V := insert o S
  let : Finite V := (hS.insert o).to_subtype
  have hNet' (x : X) : ∃ v : V, dist x v.1 < ε := by
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hNet (mem_univ x))
    obtain ⟨hyS, hyBall⟩ := mem_iUnion.mp hy
    exact ⟨⟨y, mem_insert_of_mem _ hyS⟩, hyBall⟩
  let v₀ : V := ⟨o, mem_insert _ _⟩
  let v (x : X) : V := if x = o then v₀ else (hNet' x).choose
  have hv (x : X) : dist x (v x).1 < ε := by
    by_cases h : x = o
    · subst x
      simpa [v, v₀] using hε
    · simpa [v, h] using (hNet' x).choose_spec
  have hv₀ : v o = v₀ := by simp [v]
  let lead (y : V) : Path o y.1 := if h : y.1 = o then (Path.refl o).cast rfl h
    else PathConnectedSpace.somePath o y.1
  let edge (x y : V) : Path x.1 y.1 := if h : dist x.1 y.1 < δ then
    (hShort x.1 y.1 h).choose else PathConnectedSpace.somePath x.1 y.1
  have hEdge (x y : V) (h : dist x.1 y.1 < δ) (t : I) : dist (edge x y t) x.1 < R / 4 := by
    simpa only [edge, dite_eq_left h] using (hShort x.1 y.1 h).choose_spec t
  have hvClose (x : X) : dist x (v x).1 < δ := (hv x).trans_le (by linarith)
  let attach (x : X) : Path (v x).1 x := if h : x = o then
    (Path.refl o).cast (by subst x; exact congrArg Subtype.val hv₀) h
    else (hShort x (v x).1 (hvClose x)).choose.symm
  have hAttach (x : X) (t : I) : dist (attach x t) x < R / 4 := by
    by_cases h : x = o
    · subst x
      simp only [attach, dite_eq_left rfl, Path.cast_coe, Path.refl_apply, dist_self]
      positivity
    · simpa only [attach, dite_eq_right h, Path.symm_apply, Function.comp_apply] using (hShort x (v x).1 (hvClose x)).choose_spec (σ t)
  let gen (r : V × V) := FundamentalGroup.fromPath
    (mk (((lead r.1).trans (edge r.1 r.2)).trans (lead r.2).symm))
  refine Group.isMulFG_iff_finite.mpr ⟨range gen, finite_range gen, ?_⟩
  let G := Subgroup.closure (range gen)
  apply top_le_iff.mp
  intro k _
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath k)
  have hk : FundamentalGroup.fromPath (mk p) = k := congrArg FundamentalGroup.fromPath hp
  rw [← hk]
  have hA : univ ⊆ ⋃ x : X, p ⁻¹' ball x ε :=
    fun t _ => mem_iUnion.mpr ⟨p t, mem_ball_self hε⟩
  obtain ⟨t, ht0, hMono, ⟨n, hn⟩, hCells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun x => isOpen_ball.preimage p.continuous) hA
  let x (j : ℕ) := p (t j)
  let s (j : ℕ) := (lead (v (x j))).trans (attach (x j))
  have hConst (j : ℕ) (hx : x j = o) (z : I) : s j z = o := by
    have hvj : (v (x j)).1 = o := (congrArg (fun y => (v y).1) hx).trans (congrArg Subtype.val hv₀)
    have hLead (w : I) : lead (v (x j)) w = o := by simp [lead, hvj]
    have hAttach' (w : I) : attach (x j) w = o := by simp [attach, hx]
    simp only [s, Path.trans_apply]
    split_ifs
    · exact hLead _
    · exact hAttach' _
  have hG (j : ℕ) (_ : j < n) : FundamentalGroup.fromPath
      (mk (((s j).trans (p.subpath (t j) (t (j + 1)))).trans (s (j + 1)).symm)) ∈ G := by
    obtain ⟨center, hc⟩ := hCells j
    have hc₀ : dist (x j) center < ε := hc ⟨le_rfl, hMono (Nat.le_succ j)⟩
    have hc₁ : dist (x (j + 1)) center < ε := hc ⟨hMono (Nat.le_succ j), le_rfl⟩
    have hxx : dist (x (j + 1)) (x j) < 2 * ε := by
      linarith [dist_triangle (x (j + 1)) center (x j), dist_comm center (x j)]
    have hvv : dist (v (x j)).1 (v (x (j + 1))).1 < δ := by
      have h := hv (x j)
      have h' := hv (x (j + 1))
      linarith [dist_triangle (v (x j)).1 (x j) (v (x (j + 1))).1,
        dist_triangle (x j) (x (j + 1)) (v (x (j + 1))).1,
        dist_comm (v (x j)).1 (x j), dist_comm (x j) (x (j + 1))]
    let l := p.subpath (t j) (t (j + 1))
    have hL (w : I) : dist (l w) (x j) < 2 * ε := by
      have hw := hc ⟨Icc.le_convexComb (hMono (Nat.le_succ j)) w,
        Icc.convexComb_le (hMono (Nat.le_succ j)) w⟩
      change dist (l w) center < ε at hw
      linarith [dist_triangle (l w) center (x j), dist_comm center (x j)]
    have hQ₀ (w : I) : dist (attach (x j) w) (x j) < R :=
      (hAttach _ w).trans (by linarith)
    have hQ₁ (w : I) : dist ((attach (x (j + 1))).symm w) (x j) < R := by
      have h := hAttach (x (j + 1)) (σ w)
      change dist ((attach (x (j + 1))).symm w) (x (j + 1)) < R / 4 at h
      linarith [dist_triangle ((attach (x (j + 1))).symm w) (x (j + 1)) (x j)]
    have hL' (w : I) : dist (l w) (x j) < R := (hL w).trans_le (by linarith)
    have hE (w : I) : dist (edge (v (x j)) (v (x (j + 1))) w) (x j) < R := by
      have h := hEdge _ _ hvv w
      have h' := hv (x j)
      linarith [dist_triangle (edge (v (x j)) (v (x (j + 1))) w) (v (x j)).1 (x j),
        dist_comm (v (x j)).1 (x j)]
    let d := ((attach (x j)).trans l).trans (attach (x (j + 1))).symm
    let e := edge (v (x j)) (v (x (j + 1)))
    obtain ⟨i, hi⟩ := hChart (x j) (mem_univ _)
    have hd (w : I) : d w ∈ U i :=
      hi (trans_dist_lt _ _ (trans_dist_lt _ _ hQ₀ hL') hQ₁ w)
    have he (w : I) : e w ∈ U i := hi (hE w)
    have hDE := paths_homotopic_of_stay (hSimple i)
      (by simpa only [Path.source] using hd 0) (by simpa only [Path.target] using hd 1) d e hd he
    have hEq := pathTransport_eq_of_detour (lead (v (x j))) (lead (v (x (j + 1))))
      (attach (x j)) (attach (x (j + 1))) l e hDE
    change FundamentalGroup.fromPath (mk (((s j).trans l).trans (s (j + 1)).symm)) ∈ G
    rw [hEq]
    exact Subgroup.subset_closure (mem_range_self (v (x j), v (x (j + 1))))
  have hn' := hn n le_rfl
  have hEnd : (s n).cast rfl ((congrArg p hn').trans p.target).symm = Path.refl o :=
    DFunLike.ext _ _ (hConst n ((congrArg p hn').trans p.target))
  have hP := basedPath_subdivision_transports_mem_subgroup p t n ht0 hn' s
    (hConst 0 ((congrArg p ht0).trans p.source)) G hG
  rwa [hEnd, Path.refl_symm, mk_trans, mk_refl, trans_refl] at hP

end Metric

/-- The fundamental group of a compact connected Hausdorff real
manifold with corners is finitely generated. -/
theorem compactManifold_fundamentalGroup_isMulFG
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (model : ModelWithCorners ℝ E H) (o : X) : IsMulFG (FundamentalGroup X o) := by
  let : TopologicalSpace.MetrizableSpace X := Manifold.metrizableSpace model X
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hLocal : LocallyPathConnectedSpace X := by
    apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
    intro x U hU hx
    obtain ⟨V, hV, hxV, hVU, hVC⟩ := exists_simplyConnected_open_chart_neighborhood model x hU hx
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    exact ((hVC.isPathConnected).joinedIn x hxV y hy).mono hVU
  let := hLocal
  let : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  choose U hU hMem _ hS using
    (fun x : X => exists_simplyConnected_open_chart_neighborhood model x isOpen_univ (mem_univ _))
  exact fundamentalGroup_isMulFG_of_compact_chartCover U hU (fun x => ⟨x, hMem x⟩) hS o

end

end Uniruledness.AbelianCover

import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Subpath

/-!
# Simple connectedness from an open chart cover with a common point
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private def pathInSubtype {U : Set X} {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    (p : Path a b) (hp : ∀ t, p t ∈ U) : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

set_option backward.isDefEq.respectTransparency false in
/-- Paths with matching endpoints in a simply connected subset are
homotopic in the ambient space. -/
theorem paths_homotopic_of_stay {U : Set X} (hU : IsSimplyConnected U)
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) (p q : Path a b)
    (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    p.Homotopic q := by
  letI := hU.simplyConnectedSpace
  let P := pathInSubtype ha hb p hp
  let Q := pathInSubtype ha hb q hq
  have h := (SimplyConnectedSpace.paths_homotopic P Q).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
  have hP : P.map continuous_subtype_val = p := by ext t; rfl
  have hQ : Q.map continuous_subtype_val = q := by ext t; rfl
  change (P.map continuous_subtype_val).Homotopic (Q.map continuous_subtype_val) at h
  rwa [hP, hQ] at h

private theorem compare_with_changed_endpoints {o a b a' b' : X}
    (Q : ∀ x : X, Path.Homotopic.Quotient o x)
    (ha : a = a') (hb : b = b')
    {P : Path.Homotopic.Quotient a b} {P' : Path.Homotopic.Quotient a' b'}
    (h : HEq P P') (hQ : (Q a).trans P = Q b) : (Q a').trans P' = Q b' := by
  subst a'
  subst b'
  exact (eq_of_heq h) ▸ hQ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If simply connected open charts cover a space, all contain the
same point, and their pairwise overlaps are path connected, then the
whole space is simply connected. -/
theorem simplyConnectedSpace_of_commonPoint_chartCover {ι : Type*} (U : ι → Set X)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    (hCharts : ∀ i, IsSimplyConnected (U i))
    (hOverlap : ∀ i j, IsPathConnected (U i ∩ U j))
    (o : X) (ho : ∀ i, o ∈ U i) : SimplyConnectedSpace X := by
  classical
  let c (x : X) := (hCover x).choose
  have hc (x : X) : x ∈ U (c x) := (hCover x).choose_spec
  let localPath (i : ι) (x : X) (hx : x ∈ U i) : JoinedIn (U i) o x :=
    (hCharts i).isPathConnected.joinedIn o (ho i) x hx
  let q (x : X) : Path o x := (localPath (c x) x (hc x)).somePath
  let Q (x : X) : Path.Homotopic.Quotient o x := mk (q x)
  have hChart (i : ι) (x : X) (hx : x ∈ U i) (p : Path o x) (hp : ∀ t, p t ∈ U i) :
      Q x = mk p := by
    let r := (hOverlap (c x) i).joinedIn o ⟨ho _, ho _⟩ x ⟨hc x, hx⟩
    apply eq.mpr
    exact (paths_homotopic_of_stay (hCharts (c x)) (ho _) (hc x) (q x) r.somePath
      (localPath (c x) x (hc x)).somePath_mem (fun t => (r.somePath_mem t).1)).trans
      (paths_homotopic_of_stay (hCharts i) (ho i) hx r.somePath p
        (fun t => (r.somePath_mem t).2) hp)
  have hStep {x y : X} (p : Path x y) (i : ι) (hp : ∀ t, p t ∈ U i) :
      (Q x).trans (mk p) = Q y := by
    have hx : x ∈ U i := by simpa only [p.source] using hp 0
    have hy : y ∈ U i := by simpa only [p.target] using hp 1
    let l := localPath i x hx
    have hL : ∀ t, (l.somePath.trans p) t ∈ U i := by
      intro t
      have hMem : (l.somePath.trans p) t ∈ range (l.somePath.trans p) := mem_range_self t
      rw [Path.trans_range] at hMem
      rcases hMem with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact hs ▸ l.somePath_mem s
      · exact hs ▸ hp s
    rw [hChart i x hx l.somePath l.somePath_mem, ← mk_trans]
    exact (hChart i y hy _ hL).symm
  have hPath {x y : X} (p : Path x y) : (Q x).trans (mk p) = Q y := by
    let V (i : ι) := p ⁻¹' U i
    have hV : univ ⊆ ⋃ i, V i := by
      intro t _
      obtain ⟨i, hi⟩ := hCover (p t)
      exact mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨t, h₀, hMono, ⟨n, hn⟩, hSeg⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (hOpen i).preimage p.continuous) hV
    have hInd (j : ℕ) : (Q (p 0)).trans (mk (p.subpath 0 (t j))) = Q (p (t j)) := by
      induction j with
      | zero =>
        have h : (Q (p 0)).trans (mk (p.subpath 0 0)) = Q (p 0) := by
          rw [Path.subpath_self, mk_refl, trans_refl]
        exact h₀.symm ▸ h
      | succ j hj =>
        obtain ⟨i, hi⟩ := hSeg j
        have hSame : ∀ s, (p.subpath (t j) (t (j + 1))) s ∈ U i := by
          intro s
          have hm : (p.subpath (t j) (t (j + 1))) s ∈ range (p.subpath (t j) (t (j + 1))) :=
            mem_range_self s
          rw [Path.range_subpath_of_le p _ _ (hMono (Nat.le_succ j))] at hm
          obtain ⟨z, hz, hEq⟩ := hm
          exact hEq ▸ hi hz
        have h := hStep (p.subpath (t j) (t (j + 1))) i hSame
        rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p 0 (t j) (t (j + 1)), ← trans_assoc, hj]
        exact h
    have hWhole : (Q (p 0)).trans (mk (p.subpath 0 1)) = Q (p 1) :=
      hn n le_rfl ▸ hInd n
    have hCast : HEq (mk (p.subpath 0 1)) (mk p) := by
      rw [Path.subpath_zero_one, mk_cast]
      exact cast_heq p.source p.target
    exact compare_with_changed_endpoints Q p.source p.target hCast hWhole
  apply simply_connected_iff_paths_homotopic'.mpr
  refine ⟨⟨⟨o⟩, fun x y => ⟨(q x).symm.trans (q y)⟩⟩, ?_⟩
  intro x y p p'
  apply eq.mp
  have h := (hPath p).trans (hPath p').symm
  have hCancel := congrArg (fun P => (Q x).symm.trans P) h
  simpa [← trans_assoc] using hCancel

private theorem pathQuotient_cast_outer_trans {a a' b c c' : X}
    (u : Path.Homotopic.Quotient a b) (v : Path.Homotopic.Quotient b c)
    (ha : a' = a) (hc : c' = c) :
    (u.cast ha rfl).trans (v.cast rfl hc) = (u.trans v).cast ha hc := by
  subst a'
  subst c'
  simp

set_option maxRecDepth 3072 in
set_option maxHeartbeats 23000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Paths can be homotoped into a dense subset if there is an open
cover by simply connected sets whose intersections with the subset
are path connected. The endpoints are kept fixed. -/
theorem pathQuotient_map_surjective_of_dense_chartCover [LocallyPathConnectedSpace X]
    (D : Set X) (hDense : Dense D) {ι : Type*} (U : ι → Set X)
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    (hCharts : ∀ i, IsSimplyConnected (U i)) (hLocal : ∀ i, IsPathConnected (D ∩ U i))
    {x y : D} (P : Path.Homotopic.Quotient x.val y.val) :
    ∃ Q : Path.Homotopic.Quotient x y, Q.map ⟨Subtype.val, continuous_subtype_val⟩ = P := by
  classical
  obtain ⟨p⟩ := P
  let V (i : ι) := p ⁻¹' U i
  have hV : univ ⊆ ⋃ i, V i := by
    intro s _
    obtain ⟨i, hi⟩ := hCover (p s)
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, h₀, hMono, ⟨n, hn⟩, hSeg⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun i => (hOpen i).preimage p.continuous) hV
  choose c hC using hSeg
  have hLeft (j : ℕ) : p (t j) ∈ U (c j) := hC j ⟨le_rfl, hMono (Nat.le_succ j)⟩
  have hRight (j : ℕ) : p (t (j + 1)) ∈ U (c j) := hC j ⟨hMono (Nat.le_succ j), le_rfl⟩
  let O (j : ℕ) := U (c j.pred) ∩ U (c j)
  have hO (j : ℕ) : p (t j) ∈ O j := by
    cases j with
    | zero => exact ⟨hLeft 0, hLeft 0⟩
    | succ j => exact ⟨hRight j, hLeft (j + 1)⟩
  have hPick (j : ℕ) : ∃ q : D, ∃ b : Path (p (t j)) q.val, ∀ s, b s ∈ O j := by
    have hOpenO : IsOpen (O j) := (hOpen _).inter (hOpen _)
    obtain ⟨W, ⟨hW, hxW, hWconn⟩, hSub⟩ :=
      (isOpen_isPathConnected_basis (p (t j))).mem_iff.mp (hOpenO.mem_nhds (hO j))
    obtain ⟨q, hqW, hqD⟩ := hDense.inter_open_nonempty W hW ⟨p (t j), hxW⟩
    let b := hWconn.joinedIn (p (t j)) hxW q hqW
    exact ⟨⟨q, hqD⟩, b.somePath, fun s => hSub (b.somePath_mem s)⟩
  let d (j : ℕ) : D := if t j = 0 then x else if t j = 1 then y else (hPick j).choose
  have hd₀ (j : ℕ) (hj : t j = 0) : d j = x := by simp [d, hj]
  have hd₁ (j : ℕ) (hj : t j = 1) : d j = y := by
    have h10 : (1 : unitInterval) ≠ 0 := by
      intro h
      have := congrArg Subtype.val h
      norm_num at this
    simp [d, hj, h10]
  have hConnector (j : ℕ) : ∃ b : Path (p (t j)) (d j).val, ∀ s, b s ∈ O j := by
    by_cases hj : t j = 0
    · have hEq : (d j).val = p (t j) := by rw [hd₀ j hj, hj, p.source]
      exact ⟨(Path.refl (p (t j))).cast rfl hEq, fun s => hO j⟩
    · by_cases hj' : t j = 1
      · have hEq : (d j).val = p (t j) := by rw [hd₁ j hj', hj', p.target]
        exact ⟨(Path.refl (p (t j))).cast rfl hEq, fun s => hO j⟩
      · obtain ⟨b, hb⟩ := (hPick j).choose_spec
        have hEq : (d j).val = (hPick j).choose.val := by simp only [d, if_neg hj, if_neg hj']
        exact ⟨b.cast rfl hEq, hb⟩
  choose b hB using hConnector
  let incl : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let A (j : ℕ) := (mk (p.subpath 0 (t j))).cast p.source.symm rfl
  have hInd (j : ℕ) : ∃ q : Path.Homotopic.Quotient x (d j),
      q.map incl = (A j).trans (mk (b j)) := by
    induction j with
    | zero =>
      let q := (Path.refl x).cast rfl (hd₀ 0 h₀)
      let a := (p.subpath 0 (t 0)).cast p.source.symm rfl
      have hX : x.val ∈ U (c 0) := by simpa only [h₀, p.source] using hLeft 0
      have hY : (d 0).val ∈ U (c 0) := by rw [hd₀ 0 h₀]; exact hX
      have hA (s) : a s ∈ U (c 0) := by
        change (p.subpath 0 (t 0)) s ∈ _
        have hEval := congrArg (fun v : unitInterval => (p.subpath 0 v) s) h₀
        change (p.subpath 0 (t 0)) s = (p.subpath 0 0) s at hEval
        rw [hEval, Path.subpath_self, Path.refl_apply, p.source]
        exact hX
      have hP (s) : (a.trans (b 0)) s ∈ U (c 0) := by
        have hMem := mem_range_self s (f := a.trans (b 0))
        rw [Path.trans_range] at hMem
        rcases hMem with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ht ▸ hA t
        · exact ht ▸ (hB 0 t).2
      refine ⟨mk q, ?_⟩
      change (mk q).map incl = (mk a).trans (mk (b 0))
      rw [← mk_map, ← mk_trans]
      apply eq.mpr
      exact paths_homotopic_of_stay (hCharts (c 0)) hX hY _ _ (fun _ => hX) hP
    | succ j hj =>
      obtain ⟨q, hq⟩ := hj
      let s := p.subpath (t j) (t (j + 1))
      have hS (v) : s v ∈ U (c j) := by
        have hMem := mem_range_self v (f := s)
        change s v ∈ range (p.subpath (t j) (t (j + 1))) at hMem
        rw [Path.range_subpath_of_le p _ _ (hMono (Nat.le_succ j))] at hMem
        obtain ⟨w, hw, he⟩ := hMem
        exact he ▸ hC j hw
      have hQ : (d j).val ∈ U (c j) := by simpa only [Path.target] using (hB j 1).2
      have hR : (d (j + 1)).val ∈ U (c j) := by
        have h := (hB (j + 1) 1).1
        change b (j + 1) 1 ∈ U (c j) at h
        simpa only [Path.target] using h
      let W := (hLocal (c j)).joinedIn (d j).val ⟨(d j).property, hQ⟩
        (d (j + 1)).val ⟨(d (j + 1)).property, hR⟩
      let w := pathInSubtype (d j).property (d (j + 1)).property W.somePath
        (fun v => (W.somePath_mem v).1)
      have hJoin {a b c' : X} (r : Path a b) (s : Path b c')
          (hr : ∀ v, r v ∈ U (c j)) (hs : ∀ v, s v ∈ U (c j)) (v : unitInterval) :
          (r.trans s) v ∈ U (c j) := by
        have hMem := mem_range_self v (f := r.trans s)
        rw [Path.trans_range] at hMem
        rcases hMem with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact hu ▸ hr u
        · exact hu ▸ hs u
      have hHom : (mk (b j)).trans ((mk w).map incl) = (mk s).trans (mk (b (j + 1))) := by
        rw [← mk_map, ← mk_trans, ← mk_trans]
        exact eq.mpr (paths_homotopic_of_stay (hCharts (c j)) (hLeft j) hR _ _
          (hJoin _ _ (fun v => (hB j v).2) (fun v => (W.somePath_mem v).2))
          (hJoin _ _ hS (fun v => (hB (j + 1) v).1)))
      have hAdvance : (A j).trans (mk s) = A (j + 1) := by
        change ((mk (p.subpath 0 (t j))).cast p.source.symm rfl).trans (mk s) = _
        rw [← cast_rfl_rfl (mk s), pathQuotient_cast_outer_trans,
          Path.Homotopic.mk_subpath_trans_mk_subpath]
      refine ⟨q.trans (mk w), ?_⟩
      have hMap : (q.trans (mk w)).map incl = (q.map incl).trans ((mk w).map incl) := by
        obtain ⟨r⟩ := q
        change ((mk r).trans (mk w)).map incl = ((mk r).map incl).trans ((mk w).map incl)
        simp only [← mk_trans, ← mk_map, Path.map_trans]
      rw [hMap, hq, trans_assoc, hHom, ← trans_assoc, hAdvance]
  obtain ⟨q, hq⟩ := hInd n
  have ht : t n = 1 := hn n le_rfl
  let e := hd₁ n ht
  have hEnd : (mk (b n)).cast rfl (congrArg Subtype.val e.symm) =
      (mk (p.subpath (t n) 1)).cast rfl p.target.symm := by
    rw [← mk_cast, ← mk_cast]
    apply eq.mpr
    have hY : y.val ∈ U (c n) := by simpa only [ht, p.target] using hLeft n
    exact paths_homotopic_of_stay (hCharts (c n)) (hLeft n) hY _ _
      (fun v => (hB n v).2) (fun v => by
        change (p.subpath (t n) 1) v ∈ _
        have hEval := congrArg (fun s : unitInterval => (p.subpath s 1) v) ht
        change (p.subpath (t n) 1) v = (p.subpath 1 1) v at hEval
        rw [hEval, Path.subpath_self, Path.refl_apply, p.target]
        exact hY)
  refine ⟨q.cast rfl e.symm, ?_⟩
  rw [map_cast, hq]
  change ((A n).trans (mk (b n))).cast rfl (congrArg Subtype.val e.symm) = mk p
  rw [← cast_rfl_rfl (A n), ← pathQuotient_cast_outer_trans, hEnd]
  change ((mk (p.subpath 0 (t n))).cast p.source.symm rfl).trans
    ((mk (p.subpath (t n) 1)).cast rfl p.target.symm) = mk p
  rw [pathQuotient_cast_outer_trans, Path.Homotopic.mk_subpath_trans_mk_subpath,
    Path.subpath_zero_one, mk_cast, Path.Homotopic.Quotient.cast_cast]
  simp

end

end Uniruledness.AbelianCover

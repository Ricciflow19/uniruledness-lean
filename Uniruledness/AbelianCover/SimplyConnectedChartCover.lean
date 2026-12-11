import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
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
private theorem paths_homotopic_of_stay {U : Set X} (hU : IsSimplyConnected U)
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

end

end Uniruledness.AbelianCover

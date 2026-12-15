import Mathlib.GroupTheory.QuotientGroup.Basic
import Uniruledness.AbelianCover.DenseChartFundamentalGroup

/-!
# The kernel of the fundamental group map into the ambient space
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- Based transports of loops in the intersections of the dense subset
with the open sets of the ambient cover. -/
def denseChartBasedLoops {ι : Type*} (D : Set X) (U : ι → Set X) (o : D) :
    Set (FundamentalGroup D o) :=
  {g | ∃ (i : ι) (a : D) (r : Path o a) (p : Path a a), (∀ s, (p s).val ∈ U i) ∧
    g = FundamentalGroup.fromPath (mk ((r.trans p).trans r.symm))}

set_option backward.isDefEq.respectTransparency false in
/-- A transported loop becomes trivial in the ambient space if
the original loop lies in a simply connected set. -/
theorem denseChartBasedLoop_map_eq_one {D U : Set X} {o a : D}
    (r : Path o a) (p : Path a a) (hp : ∀ s, (p s).val ∈ U) (hU : IsSimplyConnected U) :
    FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, X)) o
      (FundamentalGroup.fromPath (mk ((r.trans p).trans r.symm))) = 1 := by
  letI := hU.simplyConnectedSpace
  have ha : a.val ∈ U := by simpa only [p.source] using hp 0
  let u : U := ⟨a.val, ha⟩
  let P : Path u u := ⟨⟨fun s => ⟨(p s).val, hp s⟩,
    (continuous_subtype_val.comp p.continuous).subtype_mk hp⟩,
    Subtype.ext (congrArg (fun a : D => a.val) p.source),
    Subtype.ext (congrArg (fun a : D => a.val) p.target)⟩
  have hP := (SimplyConnectedSpace.paths_homotopic P (Path.refl u)).map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
  have hQ : mk (p.map continuous_subtype_val) = Path.Homotopic.Quotient.refl a.val := by
    rw [← mk_refl]
    apply eq.mpr
    exact hP
  change FundamentalGroup.fromPath (mk (((r.trans p).trans r.symm).map continuous_subtype_val)) = 1
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans, mk_symm, hQ, trans_refl, trans_symm]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a cover by simply connected ambient open sets, the kernel of
the inclusion on fundamental groups is the normal closure of the local loops. -/
theorem fundamentalGroup_map_ker_eq_normalClosure_of_dense_openCover
    [LocallyPathConnectedSpace X] {D : Set X} [PathConnectedSpace D]
    (hDense : Dense D) (hInter : ∀ W : Set X, IsOpen W → IsPathConnected W → IsPathConnected (D ∩ W))
    {ι : Type*} (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i))
    (hCover : ∀ x : X, ∃ i, x ∈ U i) (hCharts : ∀ i, IsSimplyConnected (U i)) (o : D) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(D, X)) o).ker =
      Subgroup.normalClosure (denseChartBasedLoops D U o) := by
  classical
  let ιD : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let N := Subgroup.normalClosure (denseChartBasedLoops D U o)
  change (FundamentalGroup.map ιD o).ker = N
  apply le_antisymm
  · intro g hg
    let χ := QuotientGroup.mk' N
    let r (a : D) : Path o a := if h : a = o then (Path.refl o).cast rfl h
      else (PathConnectedSpace.joined o a).somePath
    have hr : r o = Path.refl o := by simp [r]
    obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    change mk p = FundamentalGroup.toPath g at hp
    have hG : g = FundamentalGroup.fromPath (mk p) :=
      (congrArg (fun q : Path.Homotopic.Quotient o o => FundamentalGroup.fromPath q) hp).symm
    have hMap : FundamentalGroup.map ιD o g = 1 := hg
    rw [hG] at hMap
    have hNull : (p.map continuous_subtype_val).Homotopic (Path.refl o.val) := by
      apply eq.mp
      rw [mk_refl]
      exact congrArg FundamentalGroup.toPath hMap
    have hKill (i : ι) (a : D) (q : Path a a) (hq : ∀ s, (q s).val ∈ U i) :
        χ (FundamentalGroup.fromPath (mk (((r a).trans q).trans (r a).symm))) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, a, r a, q, hq, rfl⟩)
    apply (QuotientGroup.eq_one_iff _).mp
    rw [hG]
    exact fundamentalGroup_hom_eq_one_of_nullHomotopic_in_ambient hDense hInter U hOpen hCover
      χ r hr hKill p hNull
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, a, r, p, hp, rfl⟩
    exact denseChartBasedLoop_map_eq_one r p hp (hCharts i)

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.NormalizationRealNormalProjectiveBundle
import Uniruledness.AbelianCover.ToricComplexBranchComplement
import Uniruledness.AbelianCover.ToricFixedRealManifold

/-!
# Connectedness of the actual exceptional projective normal bundle
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Bundle Function Set Topology TopologicalSpace Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev R := toricRealPoints
private abbrev F := normalizationRealPoints
private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 4 → ℝ
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev N := NormalizationRealNormalProjectiveBundle
private abbrev Z := normalizationRealNormalProjectiveCore

/-- All real toric affine charts meet at the real identity of the dense
torus, so their union is path connected. -/
theorem toricRealPoints_pathConnected : PathConnectedSpace R := by
  letI := toricFixedRealChartedSpace
  let o := toricRealVertexMap 0 (fun _ => 1)
  have hOne (i : MaximalChart) : toricRealVertexMap i (fun _ => 1) = o := by
    apply Subtype.ext
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
    apply Subtype.ext
    let z : Fin 3 → ℂ := fun _ => 1
    change complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap i z).val =
      complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap 0 z).val
    rw [← toricComplexVertexMap_schemePoint i z, ← toricComplexVertexMap_schemePoint 0 z,
      complexAffinePoint_one_comp_toricChart i,complexAffinePoint_one_comp_toricChart 0]
  have hU : IsPathConnected (univ : Set R) := by
    refine ⟨o,mem_univ _,?_⟩
    intro p _
    obtain ⟨i,hi⟩ := chart_mem_atlas U p
    have hp : p ∈ (toricRealVertexChart i).source := by
      rw [hi]
      exact mem_chart_source U p
    have hCont : Continuous (toricRealVertexMap i) := by
      apply continuousOn_univ.mp
      have h := (toricRealVertexChart i).continuousOn_invFun
      rw [toricRealVertexChart_target] at h
      exact h
    have hPath := (isPathConnected_univ (X := U)).image hCont
    have ho : o ∈ toricRealVertexMap i '' univ := ⟨fun _ => 1,mem_univ _,hOne i⟩
    have hp' : p ∈ toricRealVertexMap i '' univ :=
      ⟨toricRealVertexChart i p,mem_univ _,(toricRealVertexChart i).left_inv hp⟩
    exact (hPath.joinedIn o ho p hp').mono (subset_univ _)
  letI := isPathConnected_iff_pathConnectedSpace.mp hU
  exact (Homeomorph.Set.univ R).pathConnectedSpace

/-- The original real fixed locus is path connected by its actual
homeomorphism to the real toric base. -/
theorem normalizationRealPoints_pathConnected : PathConnectedSpace F := by
  letI := toricRealPoints_pathConnected
  exact normalizationRealProjectionHomeomorph.symm.pathConnectedSpace

/-- The real projective three-space fiber is path connected by the
surjective projectivization of punctured real four-space. -/
theorem realProjectiveThree_pathConnected : PathConnectedSpace P := by
  let S := ({0} : Set V)ᶜ
  have hRank : 1 < Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank,Module.finrank_fin_fun]
    norm_num
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank hRank 0)
  let f (v : S) : P := realProjectivePoint v.val (fun h => v.property (mem_singleton_iff.mpr h))
  have hf : Continuous f := continuous_realProjectivePoint Subtype.val continuous_subtype_val _
  have hs : Surjective f := by
    intro p
    obtain ⟨v,hv,rfl⟩ := realProjectivePoint_exists_rep p
    exact ⟨⟨v,hv⟩,rfl⟩
  exact hs.pathConnectedSpace hf

/-- An open surjection with connected fibers over a connected base
has a connected total space. -/
theorem connectedSpace_of_open_connected_fibers {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [ConnectedSpace B]
    (f : A → B) (hs : Surjective f) (ho : IsOpenMap f)
    (hf : ∀ b, IsConnected (f ⁻¹' ({b} : Set B))) : ConnectedSpace A := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨?_,isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  · obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨a,_⟩ := hs b
    exact ⟨a,mem_univ _⟩
  · intro u v hu hv hCover hEmpty
    have huv : Disjoint u v := Set.disjoint_left.mpr (fun x hx hy => by
      have h : x ∈ (univ : Set A) ∩ (u ∩ v) := ⟨mem_univ _,hx,hy⟩
      rw [hEmpty] at h
      exact h)
    have hImages : Disjoint (f '' u) (f '' v) := by
      apply Set.disjoint_left.mpr
      rintro b ⟨a,ha,hEq⟩ ⟨a',ha',hEq'⟩
      have h1 : a ∈ f ⁻¹' ({b} : Set B) := hEq
      have h2 : a' ∈ f ⁻¹' ({b} : Set B) := hEq'
      rcases (hf b).isPreconnected.subset_or_subset hu hv huv
        (fun x _ => hCover (mem_univ x)) with h | h
      · exact Set.disjoint_left.mp huv (h h2) ha'
      · exact Set.disjoint_left.mp huv ha (h h1)
    have hCoverB : (univ : Set B) ⊆ f '' u ∪ f '' v := by
      intro b _
      obtain ⟨a,rfl⟩ := hs b
      rcases hCover (mem_univ a) with ha | ha
      · exact Or.inl ⟨a,ha,rfl⟩
      · exact Or.inr ⟨a,ha,rfl⟩
    rcases isPreconnected_univ.subset_or_subset (ho u hu) (ho v hv) hImages hCoverB with h | h
    · left
      intro a _
      rcases hCover (mem_univ a) with ha | ha
      · exact ha
      · exact (Set.disjoint_left.mp hImages (h (mem_univ (f a))) ⟨a,ha,rfl⟩).elim
    · right
      intro a _
      rcases hCover (mem_univ a) with ha | ha
      · exact (Set.disjoint_left.mp hImages ⟨a,ha,rfl⟩ (h (mem_univ (f a)))).elim
      · exact ha

/-- The actual exceptional normal projective bundle is connected,
as required for a single orientation choice on the gluing overlap. -/
theorem normalizationRealNormalProjectiveBundle_connected : ConnectedSpace N := by
  letI := normalizationRealPoints_pathConnected
  letI := realProjectiveThree_pathConnected
  have hs : Surjective Z.proj := fun p => ⟨⟨p,realProjectiveCoordinateMap 0 0⟩,rfl⟩
  apply connectedSpace_of_open_connected_fibers Z.proj hs Z.isOpenMap_proj
  intro p
  let e := (Z.localTriv p).toOpenPartialHomeomorph
  let g (v : P) := e.symm (p,v)
  have hp : p ∈ Z.baseSet p := Z.mem_baseSet_at p
  have hTarget (v : P) : (p,v) ∈ e.target := ⟨hp,mem_univ _⟩
  have hg : Continuous g := continuousOn_univ.mp
    (e.continuousOn_invFun.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun v _ => hTarget v))
  have hRange : range g = Z.proj ⁻¹' ({p} : Set F) := by
    ext n
    constructor
    · rintro ⟨v,rfl⟩
      have h := e.right_inv (hTarget v)
      exact ((Z.localTriv p).proj_toFun _ (e.map_target (hTarget v))).symm.trans (congrArg Prod.fst h)
    · intro hn
      have hProj : n.proj = p := hn
      have hSrc : n ∈ e.source := by
        change n.proj ∈ Z.baseSet p
        rwa [hProj]
      refine ⟨(e n).2,?_⟩
      change e.symm (p,(e n).2) = n
      have hPair : (p,(e n).2) = e n := Prod.ext
        (((Z.localTriv p).proj_toFun n hSrc).trans hProj).symm rfl
      rw [hPair,e.left_inv hSrc]
  rw [← hRange]
  exact isConnected_range hg

end

end Uniruledness.AbelianCover

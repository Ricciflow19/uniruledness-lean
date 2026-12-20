import Uniruledness.AbelianCover.RealProjectiveLinearAction
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Actual real projectivization of a finite-dimensional vector bundle core
-/

namespace Uniruledness.AbelianCover

open Bundle Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

variable {X E ι : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Fintype I] [DecidableEq I]

private abbrev V (I : Type) := I → ℝ
private abbrev P (I : Type) := ↥(realProjectivePoints I)

/-- In fixed homogeneous coordinates, the vector bundle transition is
conjugate to its original continuous linear tangent transition. -/
def projectiveBundleLinearTransition (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i j : ι) (x : X) : V I →L[ℝ] V I :=
  L.toContinuousLinearMap.comp ((B.coordChange i j x).comp L.symm.toContinuousLinearMap)

theorem projectiveBundleLinearTransition_injective (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i j : ι) (x : X) (hx : x ∈ B.baseSet i ∩ B.baseSet j) :
    Injective (projectiveBundleLinearTransition B L i j x) := by
  intro u v h
  have he : B.coordChange i j x (L.symm u) = B.coordChange i j x (L.symm v) := L.injective h
  have hi (w : E) : B.coordChange j i x (B.coordChange i j x w) = w :=
    (B.coordChange_comp i j i x ⟨hx, hx.1⟩ w).trans (B.coordChange_self i x hx.1 w)
  exact L.symm.injective ((hi (L.symm u)).symm.trans ((congrArg (B.coordChange j i x) he).trans (hi (L.symm v))))

theorem projectiveBundleLinearTransition_continuousOn (B : VectorBundleCore ℝ X E ι)
    (L : E ≃L[ℝ] V I) (i j : ι) :
    ContinuousOn (projectiveBundleLinearTransition B L i j) (B.baseSet i ∩ B.baseSet j) :=
  continuousOn_const.clm_comp ((B.continuousOn_coordChange i j).clm_comp continuousOn_const)

/-- The induced projective transition; away from its actual open
overlap the value is immaterial and is fixed to the identity. -/
def projectiveBundleTransition (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i j : ι) (x : X) (q : P I) : P I := by
  classical
  exact if hx : x ∈ B.baseSet i ∩ B.baseSet j then
    realProjectiveLinearAction (projectiveBundleLinearTransition B L i j x)
      (projectiveBundleLinearTransition_injective B L i j x hx) q
    else q

theorem projectiveBundleTransition_apply (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i j : ι) (x : X) (hx : x ∈ B.baseSet i ∩ B.baseSet j) (q : P I) :
    projectiveBundleTransition B L i j x q =
      realProjectiveLinearAction (projectiveBundleLinearTransition B L i j x)
        (projectiveBundleLinearTransition_injective B L i j x hx) q := by
  classical
  exact dif_pos hx

theorem projectiveBundleTransition_self (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i : ι) (x : X) (hx : x ∈ B.baseSet i) (q : P I) :
    projectiveBundleTransition B L i i x q = q := by
  obtain ⟨v, hv, rfl⟩ := realProjectivePoint_exists_rep q
  rw [projectiveBundleTransition_apply B L i i x ⟨hx, hx⟩, realProjectiveLinearAction_rep]
  apply (realProjectivePoint_eq_iff _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  change v = L (B.coordChange i i x (L.symm v))
  rw [B.coordChange_self i x hx, L.apply_symm_apply]

theorem projectiveBundleTransition_comp (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i j k : ι) (x : X) (hx : x ∈ B.baseSet i ∩ B.baseSet j ∩ B.baseSet k) (q : P I) :
    projectiveBundleTransition B L j k x (projectiveBundleTransition B L i j x q) =
      projectiveBundleTransition B L i k x q := by
  have hij : x ∈ B.baseSet i ∩ B.baseSet j := hx.1
  have hjk : x ∈ B.baseSet j ∩ B.baseSet k := ⟨hx.1.2, hx.2⟩
  have hik : x ∈ B.baseSet i ∩ B.baseSet k := ⟨hx.1.1, hx.2⟩
  obtain ⟨v, hv, rfl⟩ := realProjectivePoint_exists_rep q
  rw [projectiveBundleTransition_apply B L j k x hjk, projectiveBundleTransition_apply B L i j x hij,
    projectiveBundleTransition_apply B L i k x hik]
  rw [realProjectiveLinearAction_rep (projectiveBundleLinearTransition B L i j x),
    realProjectiveLinearAction_rep (projectiveBundleLinearTransition B L j k x),
    realProjectiveLinearAction_rep (projectiveBundleLinearTransition B L i k x)]
  apply (realProjectivePoint_eq_iff _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  change L (B.coordChange i k x (L.symm v)) =
    L (B.coordChange j k x (L.symm (L (B.coordChange i j x (L.symm v)))))
  rw [L.symm_apply_apply, B.coordChange_comp i j k x hx]

theorem projectiveBundleTransition_continuousOn (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I)
    (i j : ι) :
    ContinuousOn (fun p : X × P I => projectiveBundleTransition B L i j p.1 p.2)
      ((B.baseSet i ∩ B.baseSet j) ×ˢ univ) := by
  let S := B.baseSet i ∩ B.baseSet j
  let A (x : S) := projectiveBundleLinearTransition B L i j x.val
  have hA : Continuous A := continuousOn_iff_continuous_domRestrict.mp
    (projectiveBundleLinearTransition_continuousOn B L i j)
  have hI (x : S) : Injective (A x) := projectiveBundleLinearTransition_injective B L i j x.val x.property
  have hAction := realProjectiveLinearAction_family_continuous A hI hA
  apply continuousOn_iff_continuous_domRestrict.mpr
  let f (p : ↥(S ×ˢ (univ : Set (P I)))) : S × P I := (⟨p.val.1, p.property.1⟩, p.val.2)
  have hF : Continuous f := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  apply (hAction.comp hF).congr
  intro p
  exact (projectiveBundleTransition_apply B L i j p.val.1 p.property.1 p.val.2).symm

/-- The actual real projectivization of the vector bundle, constructed
as a topological fiber bundle with the induced projective transition maps. -/
def realProjectiveBundleCore (B : VectorBundleCore ℝ X E ι) (L : E ≃L[ℝ] V I) :
    FiberBundleCore ι X (P I) where
  baseSet := B.baseSet
  isOpen_baseSet := B.isOpen_baseSet
  indexAt := B.indexAt
  mem_baseSet_at := B.mem_baseSet_at
  coordChange := projectiveBundleTransition B L
  coordChange_self := projectiveBundleTransition_self B L
  continuousOn_coordChange := projectiveBundleTransition_continuousOn B L
  coordChange_comp := projectiveBundleTransition_comp B L


section CompactTotalSpace

variable {G : Type*} [TopologicalSpace G] [Nonempty G]

/-- A fiber bundle core over compact Hausdorff base with compact fiber
has compact total space, by a finite cover with compact subsets of
the actual local trivializations. -/
theorem fiberBundleCore_compactTotalSpace [CompactSpace X] [T2Space X] [CompactSpace G]
    (Z : FiberBundleCore ι X G) :
    letI := Z.toTopologicalSpace
    CompactSpace Z.TotalSpace := by
  letI := Z.toTopologicalSpace
  letI : ∀ x, Nonempty (Z.Fiber x) := fun _ => inferInstanceAs (Nonempty G)
  have hLocal (x : X) : ∃ K ∈ 𝓝 x, IsClosed K ∧ K ⊆ Z.baseSet (Z.indexAt x) :=
    exists_mem_nhds_isClosed_subset ((Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x))
  let K (x : X) := (hLocal x).choose
  have hK (x : X) := (hLocal x).choose_spec
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hK x).1⟩)
  let D (x : X) := (Z.localTriv (Z.indexAt x)).toOpenPartialHomeomorph
  let S (x : X) := (D x).symm '' (K x ×ˢ (univ : Set G))
  have hS (x : X) : IsCompact (S x) := by
    have hCompact : IsCompact (K x ×ˢ (univ : Set G)) := (hK x).2.1.isCompact.prod isCompact_univ
    exact hCompact.image_of_continuousOn ((D x).continuousOn_invFun.mono (fun p hp => ⟨(hK x).2.2 hp.1, hp.2⟩))
  have hCover : (⋃ x ∈ t, S x) = univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨x, hx, hx'⟩ := (mem_iUnion₂.mp (ht (mem_univ p.proj)))
    have hP : p.proj ∈ K x := interior_subset hx'
    have hSrc : p ∈ (D x).source := (hK x).2.2 hP
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    refine ⟨D x p, ?_, (D x).left_inv hSrc⟩
    exact ⟨hP, mem_univ _⟩
  exact ⟨hCover ▸ t.isCompact_biUnion (fun x _ => hS x)⟩

/-- Hausdorff base and fiber give a Hausdorff total space. -/
theorem fiberBundleCore_t2TotalSpace [T2Space X] [T2Space G] (Z : FiberBundleCore ι X G) :
    letI := Z.toTopologicalSpace
    T2Space Z.TotalSpace := by
  letI := Z.toTopologicalSpace
  letI : ∀ x, Nonempty (Z.Fiber x) := fun _ => inferInstanceAs (Nonempty G)
  constructor
  intro p q hpq
  by_cases h : p.proj = q.proj
  · let e := Z.localTriv (Z.indexAt p.proj)
    have hp : p ∈ e.source := Z.mem_baseSet_at p.proj
    have hq : q ∈ e.source := by
      change q.proj ∈ Z.baseSet (Z.indexAt p.proj)
      rw [← h]
      exact Z.mem_baseSet_at p.proj
    have hNe : e p ≠ e q := fun he => hpq (e.injOn hp hq he)
    obtain ⟨U, V, hU, hV, hUp, hVq, hUV⟩ := t2_separation hNe
    refine ⟨e.source ∩ e ⁻¹' U, e.source ∩ e ⁻¹' V,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hU,
      e.continuousOn_toFun.isOpen_inter_preimage e.open_source hV, ⟨hp, hUp⟩, ⟨hq, hVq⟩, ?_⟩
    exact Set.disjoint_left.mpr (fun _ hu hv => Set.disjoint_left.mp hUV hu.2 hv.2)
  · obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ := t2_separation h
    exact ⟨Z.proj ⁻¹' U, Z.proj ⁻¹' V, hU.preimage Z.continuous_proj,
      hV.preimage Z.continuous_proj, hp, hq, hUV.preimage _⟩

end CompactTotalSpace

end

end Uniruledness.AbelianCover

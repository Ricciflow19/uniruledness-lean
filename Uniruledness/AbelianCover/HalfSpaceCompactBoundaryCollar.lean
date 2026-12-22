import Uniruledness.AbelianCover.HalfSpaceBoundaryMotionCollarChart
import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollar
import Uniruledness.AbelianCover.CompactLocalDiffeomorphNeighborhood

/-!
# A uniform smooth collar of a compact boundary
-/

namespace Uniruledness.AbelianCover

open Function Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U (d : ℕ) := Fin d → ℝ
private abbrev H (d : ℕ) := EuclideanHalfSpace (d+1)
private abbrev I (d : ℕ) := 𝓡∂ (d+1)
private abbrev J (d : ℕ) := 𝓘(ℝ,U d)
private abbrev T := EuclideanHalfSpace 1
private abbrev I₁ := 𝓡∂ 1

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (H d) M] [IsManifold (I d) ∞ M]

private abbrev P (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (H d) M] := (I d).boundary M

local instance compactBoundaryCollarCharts : ChartedSpace (U d) (P d M) :=
  linearBoundaryChartedSpace (I d) (halfSpaceLinearBoundaryCoordinates d)
local instance compactBoundaryCollarSmooth : IsManifold (J d) ∞ (P d M) :=
  linearBoundary_isManifold (I d) (halfSpaceLinearBoundaryCoordinates d)
local instance compactBoundaryCollarCompact : CompactSpace (P d M) :=
  isCompact_iff_compactSpace.mp ((I d).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact

private def strip (V : Opens T) : Opens (P d M × T) :=
  ⟨univ ×ˢ (V : Set T),isOpen_univ.prod V.isOpen⟩

private def stripProductDiffeomorph (V : Opens T) :
    (P d M × V) ≃ₘ^∞⟮(J d).prod I₁,(J d).prod I₁⟯ strip (d := d) (M := M) V :=
  { toFun := fun p => ⟨(p.1,p.2.val),mem_univ _,p.2.property⟩
    invFun := fun p => (p.val.1,⟨p.val.2,p.property.2⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (strip (d := d) (M := M) V) _).mp
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
    contMDiff_invFun := (contMDiff_fst.comp contMDiff_subtype_val).prodMk
      ((ContMDiff.subtypeVal_comp_iff V _).mp (contMDiff_snd.comp contMDiff_subtype_val)) }

set_option maxHeartbeats 6200000 in
/-- A compact smooth half-space manifold with ordinary smooth
local extensions of its boundary chart transitions has a smooth
marked collar of its full actual boundary. -/
theorem exists_halfSpaceCompactBoundaryCollar [Nonempty (P d M)]
    (A : HalfSpaceBoundaryExtensionAtlas d M) :
    ∃ C : SmoothMarkedBoundaryCollar (J d) (I d) (P d M) M,
      ∀ p, C.zeroSection p = p.val := by
  obtain ⟨Cs,hCs⟩ := exists_halfSpaceFiniteBoundaryMotion (d := d) (M := M)
  let move := halfSpaceFiniteBoundaryMotion Cs
  let f := halfSpaceBoundaryMotionCollarMap (d := d) move
  let S : Set (P d M × T) := univ ×ˢ {0}
  have hS : IsCompact S := isCompact_univ.prod isCompact_singleton
  have hfZero (p : P d M) : f (p,0) = p.val := halfSpaceFiniteBoundaryMotion_zero Cs p.val
  have hInj : InjOn f S := by
    rintro ⟨p,t⟩ hp ⟨q,s⟩ hq he
    have ht : t = 0 := hp.2
    have hs : s = 0 := hq.2
    subst t
    subst s
    rw [hfZero,hfZero] at he
    exact Prod.ext (Subtype.ext he) rfl
  have hLoc (p : P d M) :
      IsLocalDiffeomorphAt ((J d).prod I₁) (I d) ∞ f (p,0) := by
    let c := chartAt (H d) p.val
    let b := chartAt (U d) p
    have hp : p.val ∈ c.source := mem_chart_source _ _
    obtain ⟨F,hNonneg,hVel⟩ := halfSpaceFiniteBoundaryMotion_extension A Cs c
      (chart_mem_atlas _ _) p.val p.property hp
    have hPos := hVel (hCs p)
    have hw : (I d) (c p.val) = realHalfSpaceConsLinearEquiv d (0,b p) := by
      have hZero := (halfSpaceBoundaryPoint_iff_chart_zero c (chart_mem_atlas _ _) p.val hp).mp p.property
      rw [linearBoundary_chartAt_apply (I d) (halfSpaceLinearBoundaryCoordinates d) p p]
      ext i
      refine Fin.cases hZero (fun _ => rfl) i
    clear hNonneg hVel
    revert F hPos
    rw [hw]
    intro F hPos
    exact halfSpaceBoundaryMotionCollarMap_isLocalDiffeomorphAt move p F hPos
  have hLocS : IsLocalDiffeomorphOn ((J d).prod I₁) (I d) ∞ f S := by
    rintro ⟨⟨p,t⟩,ht⟩
    have h : t = 0 := ht.2
    subst t
    exact hLoc p
  obtain ⟨e,he,_,_,heEq,hSmooth,hInv⟩ := exists_openPartialHomeomorph_near_compact
    ((J d).prod I₁) (I d) f hS isOpen_univ (subset_univ _) hInj hLocS
  obtain ⟨V,hV,hSub⟩ := exists_product_open_slice_subset (0 : T) e.open_source
    (fun p => he ⟨mem_univ _,rfl⟩)
  let D₀ := stripProductDiffeomorph (d := d) (M := M) V
  let g (p : P d M × V) := e (p.1,p.2.val)
  have hgLoc : IsLocalDiffeomorph ((J d).prod I₁) (I d) ∞ g := fun p =>
    IsLocalDiffeomorphAt.comp (I d) M (D₀.isLocalDiffeomorph p)
      (isLocalDiffeomorph_openPartialHomeomorph_on_opens e hSmooth hInv (strip (d := d) (M := M) V) hSub (D₀ p))
  have hgInj : Injective g := by
    intro p q heq
    have h := e.injOn (hSub ⟨mem_univ _,p.2.property⟩) (hSub ⟨mem_univ _,q.2.property⟩) heq
    exact Prod.ext (congrArg (fun x : P d M × T => x.1) h) (Subtype.ext (congrArg (fun x : P d M × T => x.2) h))
  let C : SmoothMarkedBoundaryCollar (J d) (I d) (P d M) M :=
    ⟨hgLoc.image,V,hV,IsLocalDiffeomorph.diffeomorphToOpenRange hgLoc hgInj⟩
  refine ⟨C,fun p => ?_⟩
  change e (p,0) = p.val
  rw [heEq]
  exact hfZero p

end

end Uniruledness.AbelianCover

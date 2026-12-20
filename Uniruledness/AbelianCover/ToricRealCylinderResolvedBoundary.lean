import Uniruledness.AbelianCover.ToricRealCylinderResolutionOverlapSmooth
import Uniruledness.AbelianCover.LinearBoundaryAtlas
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-!
# Actual boundary and positive-time open collar of the resolved four-manifold
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev Q := ToricRealCylinderOrbit
private abbrev L := ↥toricRealCylinderPuncturedOrbit
private abbrev N := ↥(toricRealCylinderResolutionOpen (1 / 4 : ℝ))
private abbrev W := ToricRealCylinderResolved
private abbrev R := ↥toricRealPoints
private abbrev H := EuclideanHalfSpace 4
private abbrev U := Fin 3 → ℝ
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, U)
private abbrev f := toricRealCylinderResolutionOverlap

local instance resolvedBoundaryToricT2 : T2Space (ℙ ℂ (ToricHomogeneousIndex → ℂ)) := complexProjectivization_t2Space ToricHomogeneousIndex
local instance resolvedBoundaryOrbitT2 : T2Space Q := toricRealCylinderOrbit_t2Space
local instance resolvedBoundaryCylinderCharts : ChartedSpace H X := toricRealCylinderChartedSpace
local instance resolvedBoundaryCylinderSmooth : IsManifold I ∞ X := toricRealCylinder_isManifold
local instance resolvedBoundaryOrbitCharts : ChartedSpace H L := toricRealCylinderPuncturedOrbitChartedSpace
local instance resolvedBoundaryOrbitSmooth : IsManifold I ∞ L := toricRealCylinderPuncturedOrbit_isManifold
local instance resolvedBoundaryResolutionCharts : ChartedSpace H N := complexQuadraticResolutionOpenChartedSpace
local instance resolvedBoundaryResolutionSmooth : IsManifold I ∞ N := complexQuadraticResolutionOpen_isManifold
local instance resolvedBoundaryGluedCharts : ChartedSpace H W := toricRealCylinderResolvedChartedSpace
local instance resolvedBoundaryGluedSmooth : IsManifold I ∞ W := toricRealCylinderResolved_isManifold

/-- Both open inclusions into the glued resolution are local diffeomorphisms,
including at points modeled on the boundary of the half-space. -/
theorem toricRealCylinderResolved_inclusions_isLocalDiffeomorph :
    IsLocalDiffeomorph I I ∞ (openOverlapGlueInl f) ∧ IsLocalDiffeomorph I I ∞ (openOverlapGlueInr f) :=
  ⟨isLocalDiffeomorph_of_lifted_charts_withCorners I (openOverlapGlueInl_isOpenEmbedding f)
      (fun c hc => Or.inl ⟨c, hc, rfl⟩),
    isLocalDiffeomorph_of_lifted_charts_withCorners I (openOverlapGlueInr_isOpenEmbedding f)
      (fun c hc => Or.inr ⟨c, hc, rfl⟩)⟩

/-- The entire exceptional resolution disk is in the interior. -/
theorem complexQuadraticResolutionOpen_isInteriorPoint (y : N) : I.IsInteriorPoint y := by
  obtain ⟨d, hd⟩ := complexQuadraticResolutionOpenHalfChart_cover y
  let c := complexQuadraticResolutionOpenHalfChart d
  apply (fourHalfSpace_isInteriorPoint_iff_of_mem_atlas c y
    (complexQuadraticResolutionOpenHalfChart_mem_atlas d) hd).mpr
  change 0 < (I (c y)) 0
  rw [complexQuadraticResolutionOpenHalfChart_model_apply, fourInteriorAmbient_first]
  exact Real.exp_pos _

/-- The exceptional disk introduces no boundary point under the gluing. -/
theorem toricRealCylinderResolved_inr_isInteriorPoint (y : N) :
    I.IsInteriorPoint (openOverlapGlueInr f y) :=
  ((toricRealCylinderResolved_inclusions_isLocalDiffeomorph.2 y).isInteriorPoint_iff (by simp)).mp
    (complexQuadraticResolutionOpen_isInteriorPoint y)

/-- A point of the original punctured quotient is on the resolved boundary
exactly when its cylinder representative has one of the two outer times. -/
theorem toricRealCylinderResolved_inl_isBoundaryPoint_iff (p : L) (x : X)
    (hx : p.val = toricRealCylinderOrbitProjection x) :
    I.IsBoundaryPoint (openOverlapGlueInl f p) ↔ x.2.val = -1 ∨ x.2.val = 1 := by
  rw [I.isBoundaryPoint_iff_not_isInteriorPoint,
    ← (toricRealCylinderResolved_inclusions_isLocalDiffeomorph.1 p).isInteriorPoint_iff (by simp),
    ← I.isBoundaryPoint_iff_not_isInteriorPoint, toricRealCylinderPuncturedOrbit_isBoundaryPoint_iff p x hx]

/-- The actual positive-time portion of the ordinary cylinder. -/
def toricRealCylinderPositiveRegion : Opens X :=
  ⟨{x | 1 / 2 < x.2.val}, isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)⟩

private abbrev C := ↥toricRealCylinderPositiveRegion

private theorem positiveRegion_disjoint :
    Disjoint (toricRealCylinderPositiveRegion : Set X)
      (toricRealCylinderSign ⁻¹' toricRealCylinderPositiveRegion) := by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  change (1 / 2 : ℝ) < x.2.val at hx
  change (1 / 2 : ℝ) < -x.2.val at hx'
  linarith

private theorem positiveRegion_orbit_ne_center (x : C) :
    toricRealCylinderOrbitProjection x.val ≠ toricRealCylinderIsolatedOrbit := by
  intro h
  have he : toricRealCylinderOrbitProjection toricRealCylinderIsolatedPoint = toricRealCylinderOrbitProjection x.val := h.symm
  have ht : (1 / 2 : ℝ) < x.val.2.val := x.property
  rcases (involutionOrbitMap_eq_iff toricRealCylinderSign toricRealCylinderSign_involutive _ _).mp he with h' | h'
  · rw [h'] at ht
    norm_num [toricRealCylinderIsolatedPoint] at ht
  · rw [h', toricRealCylinderIsolatedPoint_fixed] at ht
    norm_num [toricRealCylinderIsolatedPoint] at ht

/-- The positive cylinder sheet maps into the punctured quotient, avoiding
the isolated orbit. -/
def toricRealCylinderPositiveOrbitMap (x : C) : L :=
  ⟨toricRealCylinderOrbitProjection x.val, positiveRegion_orbit_ne_center x⟩

/-- This ordinary positive-time cylinder sheet embeds as an open set in the punctured quotient. -/
theorem toricRealCylinderPositiveOrbitMap_isOpenEmbedding :
    IsOpenEmbedding toricRealCylinderPositiveOrbitMap := by
  have h := involutionOrbitMap_openEmbedding_of_disjoint toricRealCylinderSign
    toricRealCylinderSign_involutive toricRealCylinderSign_continuous
    toricRealCylinderPositiveRegion toricRealCylinderPositiveRegion.isOpen positiveRegion_disjoint
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact h.continuous.subtype_mk _
  · intro x y he
    exact h.injective (congrArg Subtype.val he)
  · intro S hS
    have hO := h.isOpenMap S hS
    have hEq : toricRealCylinderPositiveOrbitMap '' S =
        Subtype.val ⁻¹' ((toricRealCylinderPositiveRegion : Set X).domRestrict
          (involutionOrbitMap toricRealCylinderSign toricRealCylinderSign_involutive) '' S) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, he⟩
        exact ⟨x, hx, Subtype.ext he⟩
    rw [hEq]
    exact hO.preimage continuous_subtype_val

/-- The sheet also embeds openly in the compact resolved four-manifold. -/
def toricRealCylinderPositiveResolvedMap : C → W := openOverlapGlueInl f ∘ toricRealCylinderPositiveOrbitMap

theorem toricRealCylinderPositiveResolvedMap_isOpenEmbedding :
    IsOpenEmbedding toricRealCylinderPositiveResolvedMap :=
  (openOverlapGlueInl_isOpenEmbedding f).comp toricRealCylinderPositiveOrbitMap_isOpenEmbedding


set_option maxHeartbeats 12000000 in
/-- The positive cylinder sheet is smoothly embedded in the punctured
orbit. Its actual local coordinates are the free-sheet quotient charts. -/
theorem toricRealCylinderPositiveOrbitMap_isLocalDiffeomorph :
    IsLocalDiffeomorph I I ∞ toricRealCylinderPositiveOrbitMap := by
  intro x
  let e := chartAt H x.val
  let S : Opens X := ⟨(toricRealCylinderPositiveRegion : Set X) ∩ e.source,
    toricRealCylinderPositiveRegion.isOpen.inter e.open_source⟩
  let A : ToricRealCylinderFreeSheet :=
    ⟨S, e, inter_subset_right, positiveRegion_disjoint.mono inter_subset_left (preimage_mono inter_subset_left),
      IsManifold.chart_mem_maximalAtlas x.val, ⟨x.val, x.property, mem_chart_source H x.val⟩⟩
  let d := chartAt H x
  let c := toricRealCylinderPuncturedFreeChart A
  have hca : c ∈ IsManifold.maximalAtlas I ∞ L :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas (toricRealCylinderPuncturedFreeChart_mem_atlas A)
  let D : PartialDiffeomorph I I C H ∞ :=
    { toPartialEquiv := d.toPartialEquiv
      open_source := d.open_source
      open_target := d.open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  let B : PartialDiffeomorph I I L H ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hca
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hca }
  have hx : x ∈ d.source := mem_chart_source H x
  have hCoords (v : C) (hv : v ∈ d.source) :
      toricRealCylinderPositiveOrbitMap v ∈ c.source ∧
      c (toricRealCylinderPositiveOrbitMap v) = d v := by
    have hD := hv
    change v ∈ (chartAt H x).source at hD
    rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source] at hD
    have hE : v.val ∈ e.source := hD
    have hS : v.val ∈ A.domain := ⟨v.property, hE⟩
    have hM : (toricRealCylinderPositiveOrbitMap v).val = toricRealCylinderOrbitProjection v.val := rfl
    refine ⟨(toricRealCylinderPuncturedFreeChart_source_iff A _).mpr ⟨v.val, hS, hM.symm⟩, ?_⟩
    exact toricRealCylinderPuncturedFreeChart_apply A _ v.val hS hM
  refine ⟨D.trans B.symm, ⟨hx, ?_⟩, ?_⟩
  · change d x ∈ c.target
    rw [← (hCoords x hx).2]
    exact c.map_source (hCoords x hx).1
  · intro v hv
    change toricRealCylinderPositiveOrbitMap v = c.symm (d v)
    have h := hCoords v hv.1
    rw [← h.2, c.left_inv h.1]

/-- The positive cylinder sheet is a local diffeomorphism into the resolved manifold. -/
theorem toricRealCylinderPositiveResolvedMap_isLocalDiffeomorph :
    IsLocalDiffeomorph I I ∞ toricRealCylinderPositiveResolvedMap :=
  fun x => (toricRealCylinderPositiveOrbitMap_isLocalDiffeomorph x).comp _ _
    (toricRealCylinderResolved_inclusions_isLocalDiffeomorph.1 (toricRealCylinderPositiveOrbitMap x))

/-- The actual boundary of the smooth compact resolved four-manifold. -/
abbrev toricRealCylinderResolvedBoundary := I.boundary W

private abbrev Bd := ↥toricRealCylinderResolvedBoundary

/-- The induced ordinary three-dimensional smooth boundary atlas. -/
@[instance_reducible]
def toricRealCylinderResolvedBoundaryChartedSpace : ChartedSpace U Bd :=
  linearBoundaryChartedSpace I (halfSpaceLinearBoundaryCoordinates 3)

local instance resolvedBoundaryCharts : ChartedSpace U Bd := toricRealCylinderResolvedBoundaryChartedSpace
local instance resolvedBoundarySmooth : IsManifold J ∞ Bd :=
  linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 3)
local instance resolvedBoundaryToricCharts : ChartedSpace U R := toricFixedRealChartedSpace
local instance resolvedBoundaryToricSmooth : IsManifold J ∞ R := toricFixedRealPoints_isManifold

/-- The positive endpoint viewed in the genuine open positive-time sheet. -/
def toricRealCylinderPositiveEndpoint (y : R) : C :=
  ⟨(y, ⟨1, by norm_num⟩), by change (1 / 2 : ℝ) < 1; norm_num⟩

/-- The positive endpoint gives the boundary of the resolved cylinder. -/
def toricRealCylinderResolvedBoundaryMap (y : R) : Bd :=
  ⟨toricRealCylinderPositiveResolvedMap (toricRealCylinderPositiveEndpoint y),
    (toricRealCylinderResolved_inl_isBoundaryPoint_iff _ _ rfl).mpr (Or.inr rfl)⟩

/-- This is a bijection of the original toric threefold onto the actual boundary. -/
theorem toricRealCylinderResolvedBoundaryMap_bijective :
    Function.Bijective toricRealCylinderResolvedBoundaryMap := by
  constructor
  · intro y z h
    have h' := toricRealCylinderPositiveResolvedMap_isOpenEmbedding.injective (congrArg Subtype.val h)
    exact congrArg (fun x : C => x.val.1) h'
  · intro b
    rcases openOverlapGlue_cover f b.val with ⟨p, hp⟩ | ⟨y, hy⟩
    · obtain ⟨x, hx⟩ := involutionOrbitMap_surjective toricRealCylinderSign toricRealCylinderSign_involutive p.val
      have ht : x.2.val = -1 ∨ x.2.val = 1 :=
        (toricRealCylinderResolved_inl_isBoundaryPoint_iff p x hx.symm).mp (hp.symm ▸ b.property)
      rcases ht with ht | ht
      · refine ⟨(toricRealCylinderSign x).1, Subtype.ext ?_⟩
        have he : (toricRealCylinderPositiveEndpoint (toricRealCylinderSign x).1).val = toricRealCylinderSign x :=
          Prod.ext rfl (Subtype.ext (by change (1 : ℝ) = -x.2.val; rw [ht]; norm_num))
        change openOverlapGlueInl f (toricRealCylinderPositiveOrbitMap
          (toricRealCylinderPositiveEndpoint (toricRealCylinderSign x).1)) = b.val
        rw [← hp]
        congr 1
        apply Subtype.ext
        change toricRealCylinderOrbitProjection (toricRealCylinderPositiveEndpoint (toricRealCylinderSign x).1).val = p.val
        rw [he]
        exact (involutionOrbitMap_involution toricRealCylinderSign toricRealCylinderSign_involutive x).trans hx
      · refine ⟨x.1, Subtype.ext ?_⟩
        have he : (toricRealCylinderPositiveEndpoint x.1).val = x := Prod.ext rfl (Subtype.ext ht.symm)
        change openOverlapGlueInl f (toricRealCylinderPositiveOrbitMap (toricRealCylinderPositiveEndpoint x.1)) = b.val
        rw [← hp]
        congr 1
        apply Subtype.ext
        change toricRealCylinderOrbitProjection (toricRealCylinderPositiveEndpoint x.1).val = p.val
        rw [he]
        exact hx
    · have hB : I.IsBoundaryPoint (openOverlapGlueInr f y) := hy.symm ▸ b.property
      exact ((I.isBoundaryPoint_iff_not_isInteriorPoint _).mp hB
        (toricRealCylinderResolved_inr_isInteriorPoint y)).elim

end

end Uniruledness.AbelianCover

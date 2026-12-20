import Uniruledness.AbelianCover.ToricRealCylinderResolvedBoundary
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-!
# Smooth identification of the resolved toric-cylinder boundary
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology TopologicalSpace Uniruledness.AppendixA
open scoped ContDiff Manifold Topology LinearAlgebra.Projectivization

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev W := ToricRealCylinderResolved
private abbrev R := ↥toricRealPoints
private abbrev C := ↥toricRealCylinderPositiveRegion
private abbrev H := EuclideanHalfSpace 4
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev U := Fin 3 → ℝ
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, U)

local instance resolvedBoundarySmoothCylinderCharts : ChartedSpace H X := toricRealCylinderChartedSpace
local instance resolvedBoundarySmoothCylinderManifold : IsManifold I ∞ X := toricRealCylinder_isManifold
local instance resolvedBoundarySmoothWCharts : ChartedSpace H W := toricRealCylinderResolvedChartedSpace
local instance resolvedBoundarySmoothWManifold : IsManifold I ∞ W := toricRealCylinderResolved_isManifold
local instance resolvedBoundarySmoothRCharts : ChartedSpace U R := toricFixedRealChartedSpace
local instance resolvedBoundarySmoothRManifold : IsManifold J ∞ R := toricFixedRealPoints_isManifold

private abbrev Bd := ↥toricRealCylinderResolvedBoundary

local instance resolvedBoundarySmoothBdCharts : ChartedSpace U Bd := toricRealCylinderResolvedBoundaryChartedSpace
local instance resolvedBoundarySmoothBdManifold : IsManifold J ∞ Bd :=
  linearBoundary_isManifold I (halfSpaceLinearBoundaryCoordinates 3)

set_option maxHeartbeats 8000000 in
/-- Ordinary toric projection is smooth through both time endpoints. -/
theorem toricRealCylinderProjection_contMDiff :
    ContMDiff I J ∞ (Prod.fst : X → R) := by
  intro p
  let e := chartAt H p
  obtain ⟨⟨i, a⟩, he⟩ := chart_mem_atlas H p
  have hp : p ∈ e.source := mem_chart_source H p
  have he' : e = toricRealCylinderHalfChart i a := he.symm
  have hp' : p ∈ (toricRealCylinderHalfChart i a).source := he' ▸ hp
  let d := toricRealVertexChart i
  have hd : p.1 ∈ d.source := (toricRealCylinderHalfChart_source_iff i a p).mp hp' |>.1
  have hda : d ∈ IsManifold.maximalAtlas J ∞ R :=
    (contDiffGroupoid ∞ J).subset_maximalAtlas (mem_range_self i)
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hda hp hd).mpr
  refine ⟨continuous_fst.continuousAt, ?_⟩
  let w := I (e p)
  let F (v : E) := (incidenceHalfSpaceAmbientInv a v).2
  have hF : ContDiff ℝ ∞ F := contDiff_snd.comp (incidenceHalfSpaceAmbientInv_contDiff a)
  have hw : w ∈ range I := mem_range_self _
  have hwT : I.symm w ∈ e.target := by rw [I.left_inv]; exact e.map_source hp
  have hEq (v : E) (hR : v ∈ range I) (hT : I.symm v ∈ e.target) :
      (↑(d.extend J) ∘ Prod.fst ∘ ↑(e.extend I).symm) v = F v := by
    change toricRealVertexChart i (e.symm (I.symm v)).1 = F v
    rw [he']
    have hz : I.symm v ∈ (toricRealCylinderHalfChart i a).target := he' ▸ hT
    exact congrArg Prod.snd (cylinderHalfChart_inverse_coords i a v hR hz)
  have hNear : ∀ᶠ v in 𝓝[range I] w, I.symm v ∈ e.target :=
    I.continuousOn_symm w hw (e.open_target.mem_nhds hwT)
  have hGerm : (↑(d.extend J) ∘ Prod.fst ∘ ↑(e.extend I).symm) =ᶠ[𝓝[range I] w] F := by
    filter_upwards [self_mem_nhdsWithin, hNear] with v hv hT
    exact hEq v hv hT
  exact hF.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq w hw hwT)

set_option maxHeartbeats 8000000 in
/-- Inclusion of the actual positive endpoint is smooth into the ordinary
cylinder with its half-space atlas. -/
theorem toricRealCylinderPositiveEndpoint_ambient_contMDiff :
    ContMDiff J I ∞ (fun y : R => (toricRealCylinderPositiveEndpoint y).val) := by
  intro y
  let g (z : R) : X := (toricRealCylinderPositiveEndpoint z).val
  let d := chartAt U y
  obtain ⟨i, hd⟩ := chart_mem_atlas U y
  have hy : y ∈ d.source := mem_chart_source U y
  have hd' : d = toricRealVertexChart i := hd.symm
  let e := toricRealCylinderHalfChart i true
  have hSrc (z : R) (hz : z ∈ d.source) : g z ∈ e.source := by
    apply (toricRealCylinderHalfChart_source_iff i true (g z)).mpr
    refine ⟨hd' ▸ hz, ?_⟩
    change 1 - ((1 + 1) / 2 : ℝ) < 1
    norm_num
  have hea : e ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(i, true), rfl⟩
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hea hy (hSrc y hy)).mpr
  have hC : Continuous g := continuous_id.prodMk continuous_const
  refine ⟨hC.continuousAt, ?_⟩
  let w := d y
  let F (v : U) := incidenceHalfSpaceAmbient true (1, v)
  have hF : ContDiff ℝ ∞ F :=
    (incidenceHalfSpaceAmbient_contDiff true).comp (contDiff_const.prodMk contDiff_id)
  have hEq (v : U) (hv : v ∈ d.target) :
      (↑(e.extend I) ∘ g ∘ ↑(d.extend J).symm) v = F v := by
    change I (e (g (d.symm v))) = F v
    rw [cylinderHalfChart_coords]
    have ht : cylinderTime (g (d.symm v)) = 1 := by
      change ((1 + 1) / 2 : ℝ) = 1
      norm_num
    have hV : toricRealVertexChart i (g (d.symm v)).1 = v := by
      change toricRealVertexChart i (d.symm v) = v
      rw [← hd', d.right_inv hv]
    rw [ht, hV]
  have hNear : ∀ᶠ v in 𝓝 w, v ∈ d.target := d.open_target.eventually_mem (d.map_source hy)
  have hGerm : (↑(e.extend I) ∘ g ∘ ↑(d.extend J).symm) =ᶠ[𝓝 w] F := by
    filter_upwards [hNear] with v hv
    exact hEq v hv
  exact (hF.contDiffAt.congr_of_eventuallyEq hGerm).contDiffWithinAt

/-- The positive endpoint is smooth with values in the open positive-time cylinder. -/
theorem toricRealCylinderPositiveEndpoint_contMDiff :
    ContMDiff J I ∞ toricRealCylinderPositiveEndpoint :=
  (ContMDiff.subtypeVal_comp_iff toricRealCylinderPositiveRegion toricRealCylinderPositiveEndpoint).mp
    toricRealCylinderPositiveEndpoint_ambient_contMDiff

/-- The resolved positive-time collar region is the actual open image of
the positive cylinder sheet. -/
def toricRealCylinderResolvedCollarRegion : Opens W :=
  toricRealCylinderPositiveResolvedMap_isLocalDiffeomorph.image

/-- The positive cylinder provides a smooth diffeomorphism onto an open
collar of the resolved manifold. -/
def toricRealCylinderResolvedCollarDiffeomorph :
    C ≃ₘ^∞⟮I, I⟯ toricRealCylinderResolvedCollarRegion :=
  IsLocalDiffeomorph.diffeomorphToOpenRange toricRealCylinderPositiveResolvedMap_isLocalDiffeomorph
    toricRealCylinderPositiveResolvedMap_isOpenEmbedding.injective

/-- The actual toric boundary is smoothly embedded with its induced boundary atlas. -/
theorem toricRealCylinderResolvedBoundaryMap_contMDiff :
    ContMDiff J J ∞ toricRealCylinderResolvedBoundaryMap :=
  (linearBoundary_contMDiff_into_iff I (halfSpaceLinearBoundaryCoordinates 3) J
    toricRealCylinderResolvedBoundaryMap).mpr
    (toricRealCylinderPositiveResolvedMap_isLocalDiffeomorph.contMDiff.comp toricRealCylinderPositiveEndpoint_contMDiff)

private theorem resolvedBoundary_mem_collar (b : Bd) : b.val ∈ toricRealCylinderResolvedCollarRegion := by
  obtain ⟨y, hy⟩ := toricRealCylinderResolvedBoundaryMap_bijective.2 b
  rw [← hy]
  exact ⟨toricRealCylinderPositiveEndpoint y, rfl⟩

private def boundaryToCollar (b : Bd) : toricRealCylinderResolvedCollarRegion :=
  ⟨b.val, resolvedBoundary_mem_collar b⟩

private theorem boundaryToCollar_contMDiff :
    ContMDiff J I ∞ boundaryToCollar :=
  (ContMDiff.subtypeVal_comp_iff toricRealCylinderResolvedCollarRegion boundaryToCollar).mp
    (linearBoundary_contMDiff_inclusion I (halfSpaceLinearBoundaryCoordinates 3))

/-- Recover the original toric boundary point through the smooth inverse
collar coordinates and the ordinary toric projection. -/
def toricRealCylinderResolvedBoundaryInverse (b : Bd) : R :=
  (toricRealCylinderResolvedCollarDiffeomorph.symm (boundaryToCollar b)).val.1

theorem toricRealCylinderResolvedBoundaryInverse_contMDiff :
    ContMDiff J J ∞ toricRealCylinderResolvedBoundaryInverse :=
  toricRealCylinderProjection_contMDiff.comp (contMDiff_subtype_val.comp
    (toricRealCylinderResolvedCollarDiffeomorph.symm.contMDiff.comp boundaryToCollar_contMDiff))

theorem toricRealCylinderResolvedBoundaryInverse_left_inv :
    Function.LeftInverse toricRealCylinderResolvedBoundaryInverse toricRealCylinderResolvedBoundaryMap := by
  intro y
  have h : boundaryToCollar (toricRealCylinderResolvedBoundaryMap y) =
      toricRealCylinderResolvedCollarDiffeomorph (toricRealCylinderPositiveEndpoint y) := Subtype.ext rfl
  rw [toricRealCylinderResolvedBoundaryInverse, h, Diffeomorph.symm_apply_apply]
  rfl

theorem toricRealCylinderResolvedBoundaryInverse_right_inv :
    Function.RightInverse toricRealCylinderResolvedBoundaryInverse toricRealCylinderResolvedBoundaryMap := by
  intro b
  obtain ⟨y, rfl⟩ := toricRealCylinderResolvedBoundaryMap_bijective.2 b
  rw [toricRealCylinderResolvedBoundaryInverse_left_inv]

/-- The compact resolved cylinder is an actual smooth four-dimensional
filling of precisely the original real toric threefold. -/
def toricRealCylinderResolvedBoundaryDiffeomorph : R ≃ₘ^∞⟮J, J⟯ Bd where
  toFun := toricRealCylinderResolvedBoundaryMap
  invFun := toricRealCylinderResolvedBoundaryInverse
  left_inv := toricRealCylinderResolvedBoundaryInverse_left_inv
  right_inv := toricRealCylinderResolvedBoundaryInverse_right_inv
  contMDiff_toFun := toricRealCylinderResolvedBoundaryMap_contMDiff
  contMDiff_invFun := toricRealCylinderResolvedBoundaryInverse_contMDiff

end

end Uniruledness.AbelianCover

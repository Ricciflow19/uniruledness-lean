import Uniruledness.AbelianCover.ToricRealCylinderManifold

/-!
# Smooth ordinary affine coordinates on the real toric cylinder patches
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev X := ToricRealCylinder
private abbrev U := Fin 3 → ℝ
private abbrev V := ℝ × U
private abbrev H := EuclideanHalfSpace 4
private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓡∂ 4
private abbrev J := 𝓘(ℝ, V)

local instance toricRealCylinderAffineSmoothCoordinatesLocalInstance1 : ChartedSpace H X := toricRealCylinderChartedSpace
local instance toricRealCylinderAffineSmoothCoordinatesLocalInstance2 : IsManifold I ∞ X := toricRealCylinder_isManifold

/-- Ordinary real time and affine vertex coordinates of the actual cylinder. -/
def toricRealCylinderAffineCoordinates (i : MaximalChart) (p : X) : V :=
  (p.2.val, toricRealVertexChart i p.1)

/-- The inverse ordinary affine coordinates with the time clamped to the actual cylinder.
Inside the open time interval no clamping occurs. -/
def toricRealCylinderAffinePoint (i : MaximalChart) (v : V) : X :=
  (toricRealVertexMap i v.2,
    ⟨max (-1) (min 1 v.1), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩)

theorem toricRealCylinderAffinePoint_continuous (i : MaximalChart) :
    Continuous (toricRealCylinderAffinePoint i) := by
  have hY : Continuous (toricRealVertexMap i) :=
    ((toricComplexVertexMap_openEmbedding i).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
  have hTime : Continuous (fun v : V => max (-1) (min 1 v.1)) :=
    continuous_const.max (continuous_const.min continuous_fst)
  exact (hY.comp continuous_snd).prodMk (hTime.subtype_mk _)

theorem toricRealCylinderAffinePoint_coords (i : MaximalChart) (v : V) (hv : v.1 ∈ Icc (-1 : ℝ) 1) :
    toricRealCylinderAffineCoordinates i (toricRealCylinderAffinePoint i v) = v := by
  apply Prod.ext
  · change max (-1) (min 1 v.1) = v.1
    rw [min_eq_right hv.2, max_eq_right hv.1]
  · exact (toricRealVertexChart i).right_inv (by simp)

theorem toricRealCylinderAffinePoint_inverse (i : MaximalChart) (p : X) (hp : p.1 ∈ (toricRealVertexChart i).source) :
    toricRealCylinderAffinePoint i (toricRealCylinderAffineCoordinates i p) = p := by
  apply Prod.ext
  · exact (toricRealVertexChart i).left_inv hp
  · apply Subtype.ext
    change max (-1) (min 1 p.2.val) = p.2.val
    rw [min_eq_right p.2.property.2, max_eq_right p.2.property.1]

set_option maxHeartbeats 7000000 in
/-- Reading the real affine coordinates of the cylinder is smooth throughout
its vertex chart, including both time faces. -/
theorem toricRealCylinderAffineCoordinates_contMDiffAt (i : MaximalChart) (p : X)
    (hp : p.1 ∈ (toricRealVertexChart i).source) : ContMDiffAt I J ∞ (toricRealCylinderAffineCoordinates i) p := by
  let a : Bool := if cylinderTime p < 1 then false else true
  let c := toricRealCylinderHalfChart i a
  have hc : p ∈ c.source := by
    apply (toricRealCylinderHalfChart_source_iff i a p).mpr
    refine ⟨hp, ?_⟩
    by_cases ht : cylinderTime p < 1
    · simpa [a, ht, incidenceParameterFlip] using ht
    · have ht' : cylinderTime p = 1 := le_antisymm (toricRealCylinderTimeHomeomorph p.2).property.2 (le_of_not_gt ht)
      simp [a, ht, incidenceParameterFlip, ht']
  have hAtlas : c ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(i, a), rfl⟩
  have hAtlas' : chartAt V (toricRealCylinderAffineCoordinates i p) ∈ IsManifold.maximalAtlas J ∞ V :=
    IsManifold.chart_mem_maximalAtlas _
  apply (contMDiffAt_iff_of_mem_maximalAtlas hAtlas hAtlas' hc
    (mem_chart_source V (toricRealCylinderAffineCoordinates i p))).mpr
  have hY : ContinuousAt (fun p : X => toricRealVertexChart i p.1) p :=
    ((toricRealVertexChart i).continuousAt hp).comp continuous_fst.continuousAt
  refine ⟨(continuous_subtype_val.comp continuous_snd).continuousAt.prodMk hY, ?_⟩
  let w := I (c p)
  have hw : w ∈ range I := mem_range_self _
  have ht : I.symm w ∈ c.target := by rw [I.left_inv]; exact c.map_source hc
  let F (v : E) : V := (2 * (incidenceHalfSpaceAmbientInv a v).1 - 1, (incidenceHalfSpaceAmbientInv a v).2)
  have hF : ContDiff ℝ ∞ F := by
    have h₁ := contDiff_fst.comp (incidenceHalfSpaceAmbientInv_contDiff a)
    have h₂ := contDiff_snd.comp (incidenceHalfSpaceAmbientInv_contDiff a)
    exact ((contDiff_const.mul h₁).sub contDiff_const).prodMk h₂
  have hEq (v : E) (hv : v ∈ range I) (hV : I.symm v ∈ c.target) :
      toricRealCylinderAffineCoordinates i (c.symm (I.symm v)) = F v := by
    let q := c.symm (I.symm v)
    have h := cylinderHalfChart_inverse_coords i a v hv hV
    change (cylinderTime q, toricRealVertexChart i q.1) = incidenceHalfSpaceAmbientInv a v at h
    change (q.2.val, toricRealVertexChart i q.1) = F v
    change _ = (2 * (incidenceHalfSpaceAmbientInv a v).1 - 1, (incidenceHalfSpaceAmbientInv a v).2)
    rw [← h]
    apply Prod.ext
    · change q.2.val = 2 * ((q.2.val + 1) / 2) - 1
      ring
    · rfl
  have hNear : I.symm ⁻¹' c.target ∈ 𝓝[range I] w :=
    I.continuousOn_symm w hw (c.open_target.mem_nhds ht)
  have hGerm : (fun v => toricRealCylinderAffineCoordinates i (c.symm (I.symm v))) =ᶠ[𝓝[range I] w] F := by
    filter_upwards [hNear, self_mem_nhdsWithin] with v hv hR
    exact hEq v hR hv
  exact hF.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq w hw ht)

set_option maxHeartbeats 6000000 in
/-- The inverse real affine coordinates are smooth wherever the
time parameter is in the open cylinder interval. -/
theorem toricRealCylinderAffinePoint_contMDiffAt (i : MaximalChart) (v : V) (hv : v.1 ∈ Ioo (-1 : ℝ) 1) :
    ContMDiffAt J I ∞ (toricRealCylinderAffinePoint i) v := by
  let p := toricRealCylinderAffinePoint i v
  let c := toricRealCylinderHalfChart i false
  have hCoord := toricRealCylinderAffinePoint_coords i v ⟨hv.1.le, hv.2.le⟩
  have hTime : p.2.val = v.1 := congrArg Prod.fst hCoord
  have hp : p ∈ c.source := by
    refine (toricRealCylinderHalfChart_source_iff i false p).mpr ⟨(toricRealVertexChart i).map_target (by simp), ?_⟩
    change (p.2.val + 1) / 2 < 1
    rw [hTime]
    linarith [hv.2]
  have hAtlas : c ∈ IsManifold.maximalAtlas I ∞ X :=
    (contDiffGroupoid ∞ I).subset_maximalAtlas ⟨(i, false), rfl⟩
  apply (contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas v) hAtlas
    (mem_chart_source V v) hp).mpr
  refine ⟨(toricRealCylinderAffinePoint_continuous i).continuousAt, ?_⟩
  let F (w : V) := incidenceHalfSpaceAmbient false ((w.1 + 1) / 2, w.2)
  have hF : ContDiff ℝ ∞ F :=
    (incidenceHalfSpaceAmbient_contDiff false).comp
      (((contDiff_fst.add contDiff_const).div_const _).prodMk contDiff_snd)
  have hNear : (fun w : V => I (c (toricRealCylinderAffinePoint i w))) =ᶠ[𝓝 v] F := by
    filter_upwards [continuous_fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hv)] with w hw
    have hC := toricRealCylinderAffinePoint_coords i w ⟨hw.1.le, hw.2.le⟩
    have hT : (toricRealCylinderAffinePoint i w).2.val = w.1 := congrArg Prod.fst hC
    have hY : toricRealVertexChart i (toricRealCylinderAffinePoint i w).1 = w.2 := congrArg Prod.snd hC
    rw [cylinderHalfChart_coords]
    change incidenceHalfSpaceAmbient false (((toricRealCylinderAffinePoint i w).2.val + 1) / 2,
      toricRealVertexChart i (toricRealCylinderAffinePoint i w).1) = _
    rw [hT, hY]
  exact (hF.contDiffAt.congr_of_eventuallyEq hNear).contDiffWithinAt

end

end Uniruledness.AbelianCover

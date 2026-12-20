import Uniruledness.AbelianCover.NormalizationRealFixedLocus
import Uniruledness.AbelianCover.ToricComplexAnalyticManifold
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The real manifold of the toric base
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev U := Fin 3 → ℝ
private abbrev Y := toricComplexPoints
private abbrev F := toricRealPoints

/-- The real coordinate inclusion into complex affine coordinates. -/
def realToricCoordinateInclusion : U →L[ℝ] V :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

/-- The coordinatewise real part of a complex affine vector. -/
def realToricCoordinateProjection : V →L[ℝ] U :=
  ContinuousLinearMap.pi fun k => Complex.reCLM.comp (ContinuousLinearMap.proj k)

@[simp] theorem realToricCoordinateInclusion_apply (x : U) (k : Fin 3) :
    realToricCoordinateInclusion x k = (x k : ℂ) := rfl

@[simp] theorem realToricCoordinateProjection_apply (x : V) (k : Fin 3) :
    realToricCoordinateProjection x k = (x k).re := rfl

@[simp] theorem realToricCoordinateProjection_inclusion (x : U) :
    realToricCoordinateProjection (realToricCoordinateInclusion x) = x := by
  funext k
  simp

/-- Each real affine vertex chart on the actual toric real subset. -/
def toricRealVertexMap (i : MaximalChart) (x : U) : F :=
  ⟨toricComplexVertexMap i (realToricCoordinateInclusion x),
    (toricComplexVertexMap_mem_realPoints_iff i (realToricCoordinateInclusion x)).mpr (by intro k; simp)⟩

/-- Restrict a complex toric vertex chart to its real affine coordinates. -/
def toricRealVertexChart (i : MaximalChart) : OpenPartialHomeomorph F U := by
  let e := toricComplexVertexChart i
  let S : Set F := Subtype.val ⁻¹' e.source
  let f (q : F) := realToricCoordinateProjection (e q.val)
  let g := toricRealVertexMap i
  have hBack (q : F) (hq : q ∈ S) : realToricCoordinateInclusion (f q) = e q.val := by
    have h : toricComplexVertexMap i (e q.val) = q.val := e.left_inv hq
    have hr : toricComplexVertexMap i (e q.val) ∈ toricRealPoints := h.symm ▸ q.property
    exact funext ((toricComplexVertexMap_mem_realPoints_iff i _).mp hr)
  refine
    { toFun := f
      invFun := g
      source := S
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := e.open_source.preimage continuous_subtype_val
      open_target := isOpen_univ
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro x _
    change toricComplexVertexMap i (realToricCoordinateInclusion x) ∈ (toricComplexVertexChart i).source
    rw [toricComplexVertexChart_source]
    exact mem_range_self _
  · intro q hq
    apply Subtype.ext
    change toricComplexVertexMap i (realToricCoordinateInclusion (f q)) = q.val
    rw [hBack q hq]
    exact e.left_inv hq
  · intro x _
    change realToricCoordinateProjection (toricComplexVertexChart i (toricComplexVertexMap i (realToricCoordinateInclusion x))) = x
    rw [toricComplexVertexChart_apply_vertexMap, realToricCoordinateProjection_inclusion]
  · exact realToricCoordinateProjection.continuous.comp_continuousOn
      (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hq => hq)
  · exact (((toricComplexVertexMap_openEmbedding i).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _).continuousOn

@[simp] theorem toricRealVertexChart_source (i : MaximalChart) :
    (toricRealVertexChart i).source = Subtype.val ⁻¹' (toricComplexVertexChart i).source := rfl

@[simp] theorem toricRealVertexChart_target (i : MaximalChart) : (toricRealVertexChart i).target = univ := rfl

@[simp] theorem toricRealVertexChart_apply (i : MaximalChart) (q : F) :
    toricRealVertexChart i q = realToricCoordinateProjection (toricComplexVertexChart i q.val) := rfl

@[simp] theorem toricRealVertexChart_symm_apply (i : MaximalChart) (x : U) :
    (toricRealVertexChart i).symm x = toricRealVertexMap i x := rfl

private theorem toricRealVertexChart_cover (q : F) : ∃ i, q ∈ (toricRealVertexChart i).source := by
  obtain ⟨i, hi⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
  refine ⟨i, ?_⟩
  rw [toricRealVertexChart_source]
  change q.val ∈ (toricComplexVertexChart i).source
  rwa [toricComplexVertexChart_source]

/-- The actual real toric subset inherits its real three-dimensional affine atlas. -/
@[instance_reducible]
def toricFixedRealChartedSpace : ChartedSpace U F where
  atlas := range toricRealVertexChart
  chartAt q := toricRealVertexChart ((toricRealVertexChart_cover q).choose)
  mem_chart_source q := (toricRealVertexChart_cover q).choose_spec
  chart_mem_atlas _q := mem_range_self _

/-- The real toric base is a smooth real three-manifold. -/
theorem toricFixedRealPoints_isManifold :
    letI := toricFixedRealChartedSpace
    IsManifold (𝓘(ℝ, U)) ∞ F := by
  let := toricFixedRealChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := hf
  intro x hx
  have h : realToricCoordinateInclusion x ∈ ((toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)).source := by
    refine ⟨?_, ?_⟩
    · change realToricCoordinateInclusion x ∈ ((toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph (toricComplexVertexMap i)).source
      rw [(toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph_source]
      exact mem_univ _
    · exact hx.1.2
  have hAna := toricComplexVertexChart_transition_analyticAt i j (realToricCoordinateInclusion x) h
  have hSmooth := (hAna.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
  have hComp : ContDiffAt ℝ ∞ (fun z => realToricCoordinateProjection
      (toricComplexVertexChart j ((toricComplexVertexChart i).symm (realToricCoordinateInclusion z)))) x :=
    realToricCoordinateProjection.contDiff.contDiffAt.comp x (hSmooth.comp x realToricCoordinateInclusion.contDiff.contDiffAt)
  exact hComp.contDiffWithinAt

end

end Uniruledness.AbelianCover

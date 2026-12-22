import Mathlib.Geometry.Manifold.IsManifold.Basic
import Uniruledness.AbelianCover.ToricComplexChartTransitions

/-!
# The toric complex points as a complex analytic manifold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The chosen ordinary complex parametrizations of the vertex charts. -/
def toricComplexVertexMap : MaximalChart → V → toricComplexPoints :=
  toricComplexPoints_has_analytic_vertex_transitions.choose

theorem toricComplexVertexMap_openEmbedding (i : MaximalChart) :
    IsOpenEmbedding (toricComplexVertexMap i) :=
  toricComplexPoints_has_analytic_vertex_transitions.choose_spec.1 i

theorem toricComplexVertexMap_schemePoint (i : MaximalChart) (z : V) :
    (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ toricProjectiveEmbedding ℂ =
      complexProjectiveSchemePoint ToricHomogeneousIndex (toricComplexVertexMap i z).val :=
  toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.1 i z

/-- Read the coordinates of a toric point on an open vertex chart. -/
def toricComplexVertexChart (i : MaximalChart) : OpenPartialHomeomorph toricComplexPoints V :=
  ((toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph (toricComplexVertexMap i)).symm

theorem toricComplexVertexChart_source (i : MaximalChart) :
    (toricComplexVertexChart i).source = range (toricComplexVertexMap i) :=
  (toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph_target _

theorem toricComplexVertexChart_apply_vertexMap (i : MaximalChart) (z : V) :
    toricComplexVertexChart i (toricComplexVertexMap i z) = z :=
  (toricComplexVertexMap_openEmbedding i).toOpenPartialHomeomorph_left_inv _

private theorem toricComplexVertexChart_cover (q : toricComplexPoints) :
    ∃ i, q ∈ (toricComplexVertexChart i).source := by
  obtain ⟨i, hi⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q
  exact ⟨i, (toricComplexVertexChart_source i).symm ▸ hi⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
/-- Holomorphicity in the toric manifold's chosen affine coordinates. -/
theorem toricComplexVertexChart_transition_analyticAt (i j : MaximalChart) (z : V)
    (hz : z ∈ ((toricComplexVertexChart i).symm.trans (toricComplexVertexChart j)).source) :
    AnalyticAt ℂ (fun v => toricComplexVertexChart j ((toricComplexVertexChart i).symm v)) z := by
  let A := toricComplexVertexChart i
  let B := toricComplexVertexChart j
  let a := toricComplexVertexMap
  obtain ⟨t, ht⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.2 i j
  have hMem (v : V) (hv : v ∈ (A.symm.trans B).source) : a i v ∈ range (a j) := by
    rw [OpenPartialHomeomorph.trans_source] at hv
    have h := hv.2
    change a i v ∈ B.source at h
    rwa [toricComplexVertexChart_source] at h
  have hEq (v : V) (hv : v ∈ (A.symm.trans B).source) : t v = B (A.symm v) := by
    have h := (ht v (hMem v hv)).1
    change toricComplexVertexMap j (t v) = toricComplexVertexMap i v at h
    exact (toricComplexVertexChart_apply_vertexMap j (t v)).symm.trans
      (congrArg (toricComplexVertexChart j) h)
  exact (ht z (hMem z hz)).2.congr
    (((A.symm.trans B).open_source.eventually_mem hz).mono fun v hv => hEq v hv)

/-- The vertex charts give the toric complex points their analytic atlas. -/
def toricComplexAnalyticChartedSpace : ChartedSpace V toricComplexPoints where
  atlas := range toricComplexVertexChart
  chartAt q := toricComplexVertexChart ((toricComplexVertexChart_cover q).choose)
  mem_chart_source q := (toricComplexVertexChart_cover q).choose_spec
  chart_mem_atlas q := mem_range_self _

theorem toricComplexPoints_isManifold :
    letI := toricComplexAnalyticChartedSpace
    IsManifold (𝓘(ℂ, V)) ω toricComplexPoints := by
  letI := toricComplexAnalyticChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  intro z hz
  exact (toricComplexVertexChart_transition_analyticAt i j z hz.1).contDiffAt.contDiffWithinAt

end

end Uniruledness.AbelianCover

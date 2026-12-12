import Uniruledness.AbelianCover.NormalizationComplexAffineRadicalRatios
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering

/-!
# Base coordinates as holomorphic charts away from ramification
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA
open CategoryTheory

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cubicChart_has_unramified_analyticProjectionChart
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (a : V → toricComplexPoints)
    (E : C.complexPolynomialSolutions → normalizationComplexPoints)
    (t : C.complexPolynomialSolutions) (hE : Topology.IsOpenEmbedding E)
    (hBase : ∀ t, normalizationComplexProjection (E t) = a t.val.1)
    (hRadical : ∀ t, (E t).val.2 = branchComplexProjectiveChart C.perm t.val.2)
    (hVertex : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ toricProjectiveEmbedding ℂ =
      complexProjectiveSchemePoint ToricHomogeneousIndex (a z).val)
    (hq : normalizationComplexProjection (E t) ∈ toricComplexBranchComplement) :
    ∃ A : NormalizationComplexAnalyticChart, E t ∈ A.chart.source ∧ A.baseIndex = i ∧ A.baseChart = a ∧
      ∀ v ∈ A.chart.target, normalizationComplexProjection (A.chart.symm v) = a v := by
  rw [hBase] at hq
  have hNZ := (toricComplexBranchComplement_chart i a hVertex t.val.1).mp hq
  obtain ⟨g, ht, hCoordinates, hAnalytic⟩ := C.complexPolynomialSolutions_has_analyticProjectionChart t
    ((C.complexPolynomialSolution_avoids_branches_iff t).mp hNZ)
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let E' := hE.toOpenPartialHomeomorph E
  let chart := E'.symm.trans g
  have hTarget (v : V) (hv : v ∈ chart.target) : v ∈ g.target := by
    change v ∈ (E'.symm.trans g).target at hv
    rw [OpenPartialHomeomorph.trans_target] at hv
    exact hv.1
  have hCoord (v : V) (hv : v ∈ chart.target) : (g.symm v).val.1 = v :=
    (congrFun hCoordinates (g.symm v)).symm.trans (g.right_inv (hTarget v hv))
  let A : NormalizationComplexAnalyticChart :=
    { chart := chart
      baseIndex := i
      baseChart := a
      baseChart_schemePoint := hVertex
      radicalOrder := C.perm
      decode := fun v => (g.symm v).val
      encode := Prod.fst
      decode_analytic := fun v hv => hAnalytic v (hTarget v hv)
      encode_analytic := fun _ _ => (ContinuousLinearMap.fst ℂ V V).analyticAt _
      encode_decode := hCoord
      base_coordinate := fun v _ => hBase (g.symm v)
      radical_coordinate := fun v _ => hRadical (g.symm v) }
  refine ⟨A, ?_, rfl, rfl, fun v hv => (A.base_coordinate v hv).trans (congrArg a (hCoord v hv))⟩
  change E t ∈ (E'.symm.trans g).source
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · rw [OpenPartialHomeomorph.symm_source, hE.toOpenPartialHomeomorph_target]
    exact mem_range_self t
  · change E'.symm (E t) ∈ g.source
    rw [hE.toOpenPartialHomeomorph_left_inv E]
    exact ht

/-- An unramified point admits a chart compatible with the normalization's
holomorphic atlas whose coordinates are the affine base coordinates. -/
theorem normalizationComplexPoint_has_unramified_analyticProjectionChart
    (q : normalizationComplexPoints) (hq : normalizationComplexProjection q ∈ toricComplexBranchComplement) :
    ∃ A : NormalizationComplexAnalyticChart, q ∈ A.chart.source ∧
      ∀ v ∈ A.chart.target, normalizationComplexProjection (A.chart.symm v) = A.baseChart v := by
  obtain ⟨i, C, a, E, t, _, hE, rfl, hBase, hRadical, hVertex⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
  obtain ⟨A, hA, _, hChart, hProjection⟩ :=
    cubicChart_has_unramified_analyticProjectionChart C a E t hE hBase hRadical hVertex hq
  exact ⟨A, hA, fun v hv => (hProjection v hv).trans (congrFun hChart v).symm⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The unramified projected coordinates can be read in any specified
toric vertex chart containing the projection of the point. -/
theorem normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex
    (q : normalizationComplexPoints) (hq : normalizationComplexProjection q ∈ toricComplexBranchComplement)
    (i : MaximalChart) (z : V) (hz : normalizationComplexProjection q = toricComplexVertexMap i z) :
    ∃ A : NormalizationComplexAnalyticChart, q ∈ A.chart.source ∧
      A.baseIndex = i ∧ A.baseChart = toricComplexVertexMap i ∧
      ∀ v ∈ A.chart.target, normalizationComplexProjection (A.chart.symm v) = toricComplexVertexMap i v := by
  obtain ⟨C, hC⟩ := toricComplexVertexPoint_exists_transverse_domain i z
  obtain ⟨E, hE, hBase, hRadical, hRange⟩ := C.complexPolynomialSolutions_has_normalizationChart_with_projective_coordinates
    (toricComplexVertexMap i) (toricComplexVertexMap_openEmbedding i) (toricComplexVertexMap_schemePoint i)
  have hIn : q ∈ range E := by
    rw [hRange]
    exact ⟨z, hC, hz.symm⟩
  obtain ⟨t, rfl⟩ := hIn
  exact cubicChart_has_unramified_analyticProjectionChart C (toricComplexVertexMap i) E t hE hBase hRadical
    (toricComplexVertexMap_schemePoint i) hq

end

end Uniruledness.AbelianCover

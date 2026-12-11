import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering

/-!
# Base coordinates as holomorphic charts away from ramification
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An unramified point admits a chart compatible with the normalization's
holomorphic atlas whose coordinates are the affine base coordinates. -/
theorem normalizationComplexPoint_has_unramified_analyticProjectionChart
    (q : normalizationComplexPoints) (hq : normalizationComplexProjection q ∈ toricComplexBranchComplement) :
    ∃ A : NormalizationComplexAnalyticChart, q ∈ A.chart.source ∧
      ∀ v ∈ A.chart.target, normalizationComplexProjection (A.chart.symm v) = A.baseChart v := by
  obtain ⟨i, C, a, E, t, _, hE, rfl, hBase, hRadical, hVertex⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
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
  refine ⟨A, ?_, fun v hv => (A.base_coordinate v hv).trans (congrArg a (hCoord v hv))⟩
  change E t ∈ (E'.symm.trans g).source
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · rw [OpenPartialHomeomorph.symm_source, hE.toOpenPartialHomeomorph_target]
    exact mem_range_self t
  · change E'.symm (E t) ∈ g.source
    rw [hE.toOpenPartialHomeomorph_left_inv E]
    exact ht

end

end Uniruledness.AbelianCover

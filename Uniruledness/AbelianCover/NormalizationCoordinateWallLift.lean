import Uniruledness.AbelianCover.NormalizationExceptionalWallComplexLift
import Uniruledness.AbelianCover.NormalizationUnramifiedAnalyticCharts
import Uniruledness.AbelianCover.AtlasKahlerClassChartChange
import Uniruledness.AbelianCover.ToricCoordinateWallBranchValues

/-!
# The unramified analytic lift of the Q wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance coordinateWallLiftChartedSpace : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (a : Z) := chartAt V a

/-- The degree-one test curve for Q lifts with all projective radical coordinates equal. -/
def normalizationQWallAffineLift (e : Fin 2) : C(ℂ, Z) :=
  normalizationConstantRadicalWallAffineLift 9 (fun e z b => toricCoordinateWall_Q_branch_value e b z) e

theorem normalizationQWallAffineLift_projection (e : Fin 2) (z : ℂ) :
    normalizationComplexProjection (normalizationQWallAffineLift e z) = toricWallAffineParametrization 9 e z :=
  normalizationConstantRadicalWallAffineLift_projection 9 (fun e z b => toricCoordinateWall_Q_branch_value e b z) e z

theorem normalizationQWallAffineLift_unramified (e : Fin 2) (z : ℂ) :
    normalizationComplexProjection (normalizationQWallAffineLift e z) ∈ toricComplexBranchComplement := by
  rw [normalizationQWallAffineLift_projection]
  exact toricWallAffineParametrization_avoids_branch_of_constant 9
    (fun e z b => toricCoordinateWall_Q_branch_value e b z) e z

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The lifted Q wall is an immersion in every ordinary chart containing the parameter point. -/
theorem normalizationQWallAffineLift_chart_analyticAt_and_immersion (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationQWallAffineLift e z ∈ (c a).source) :
    AnalyticAt ℂ (c a ∘ normalizationQWallAffineLift e) z ∧
      fderiv ℂ (c a ∘ normalizationQWallAffineLift e) z 1 ≠ 0 := by
  let L := normalizationQWallAffineLift e
  let P := wallComplexAffineAxis 9 e
  let i := wallChart 9 e
  let B := (normalizationComplexPoint_has_analyticChart a).choose
  have hProj (t : ℂ) : normalizationComplexProjection (L t) = toricComplexVertexMap i (P t) :=
    normalizationQWallAffineLift_projection e t
  obtain ⟨A, hA, _, _, hAP⟩ := normalizationComplexPoint_has_unramified_analyticProjectionChart_in_vertex
    (L z) (normalizationQWallAffineLift_unramified e z) i (P z) (hProj z)
  have hCoord (t : ℂ) (ht : L t ∈ A.chart.source) : A.chart (L t) = P t := by
    have hp := hAP (A.chart (L t)) (A.chart.map_source ht)
    rw [A.chart.left_inv ht] at hp
    exact (toricComplexVertexMap_openEmbedding i).injective (hp.symm.trans (hProj t))
  let T := A.chart.symm.trans B.chart
  have hx : P z ∈ T.source := by
    rw [← hCoord z hA]
    refine ⟨A.chart.map_source hA, ?_⟩
    change A.chart.symm (A.chart (L z)) ∈ B.chart.source
    rwa [A.chart.left_inv hA]
  have hNear : T ∘ (P : ℂ → V) =ᶠ[𝓝 z] c a ∘ L := by
    filter_upwards [L.continuous.continuousAt.eventually (A.chart.open_source.eventually_mem hA)] with t ht
    change B.chart (A.chart.symm (P t)) = B.chart (L t)
    rw [← hCoord t ht, A.chart.left_inv ht]
  have hT : AnalyticAt ℂ T (P z) := A.transition_analyticAt B (P z) hx.1 hx.2
  refine ⟨(hT.comp (P.analyticAt z)).congr hNear, ?_⟩
  have hTx : T (P z) = B.chart (L z) := hNear.eq_of_nhds
  have hS : T (P z) ∈ (B.chart.symm.trans A.chart).source := by
    rw [hTx]
    refine ⟨B.chart.map_source hz, ?_⟩
    change B.chart.symm (B.chart (L z)) ∈ A.chart.source
    rwa [B.chart.left_inv hz]
  have hInv : AnalyticAt ℂ (B.chart.symm.trans A.chart) (T (P z)) :=
    B.transition_analyticAt A (T (P z)) hS.1 hS.2
  have hInjective := analyticChartTransition_fderiv_injective A.chart B.chart (P z) hx hT hInv
  have hComp := fderiv_comp z hT.differentiableAt P.differentiableAt
  rw [P.hasFDerivAt.fderiv] at hComp
  rw [← hNear.fderiv_eq (𝕜 := ℂ), hComp]
  intro hZero
  have hP : P 1 = 0 := hInjective (hZero.trans (map_zero _).symm)
  have hAt := congrFun hP (wallAxis 9 e)
  change wallComplexAffineAxis 9 e 1 (wallAxis 9 e) = 0 at hAt
  rw [wallComplexAffineAxis_apply, if_pos (rfl : wallAxis 9 e = wallAxis 9 e)] at hAt
  exact one_ne_zero hAt

theorem normalizationQWallAffineLift_chart_analyticAt (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationQWallAffineLift e z ∈ (c a).source) :
    AnalyticAt ℂ (c a ∘ normalizationQWallAffineLift e) z :=
  (normalizationQWallAffineLift_chart_analyticAt_and_immersion e a z hz).1

theorem normalizationQWallAffineLift_chart_fderiv_one_ne_zero (e : Fin 2) (a : Z) (z : ℂ)
    (hz : normalizationQWallAffineLift e z ∈ (c a).source) :
    fderiv ℂ (c a ∘ normalizationQWallAffineLift e) z 1 ≠ 0 :=
  (normalizationQWallAffineLift_chart_analyticAt_and_immersion e a z hz).2

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryPartitions
import Uniruledness.AbelianCover.ToricBranchComplementAffineFundamentalGroup

/-!
# The affine chart complementary to the P line on the toric surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry MeasureTheory Set Uniruledness.AppendixA

noncomputable section

private abbrev B := toricRayZeroComplexPoints
private abbrev X := Fin 2 → ℂ

private theorem sixthChart_rayZero : chartFacet (6 : MaximalChart) (0 : Fin 3) = 0 := by decide

/-- The affine plane chart of the exceptional surface that omits ray two. -/
def toricRayZeroFullMeasureChart : OpenPartialHomeomorph B X := toricRayZeroTangentChart 6 0 sixthChart_rayZero

theorem toricRayZeroFullMeasureChart_target : toricRayZeroFullMeasureChart.target = univ := rfl

private theorem boundary_chart_cases (i : MaximalChart) (k : Fin 3) :
    chartFacet i k = 0 → k = 0 ∧ (i = 4 ∨ i = 5 ∨ i = 6) := by decide +revert

private theorem chartFacet_not_mem_fullMeasureChart (i : MaximalChart) (k : Fin 3) :
    i = 4 ∨ i = 5 ∨ i = 6 → (chartFacet i k ∉ chartFacets 6 ↔ i ≠ 6 ∧ k = 1) := by decide +revert

/-- Outside the full-measure chart, the coordinates in a different
boundary chart satisfy the equation of a complex hyperplane. -/
theorem toricRayZeroTangentMap_mem_fullMeasureChart_iff (i : MaximalChart) (k : Fin 3)
    (hk : chartFacet i k = 0) (x : X) :
    toricRayZeroTangentMap i k hk x ∈ toricRayZeroFullMeasureChart.source ↔ i = 6 ∨ x 0 ≠ 0 := by
  obtain ⟨rfl, hi⟩ := boundary_chart_cases i k hk
  have hC : (rayZeroNormalProductEquiv 0).symm (x, 0) 1 = x 0 :=
    congrFun (congrArg Prod.fst ((rayZeroNormalProductEquiv 0).apply_symm_apply (x, 0))) 0
  rw [toricRayZeroFullMeasureChart, toricRayZeroTangentChart_source 6 0 sixthChart_rayZero,
    toricComplexVertexChart_source]
  change toricComplexVertexMap i ((rayZeroNormalProductEquiv 0).symm (x, 0)) ∈ range (toricComplexVertexMap 6) ↔ _
  rw [toricComplexVertexMap_mem_other_range_iff, complexToricChartOverlap]
  change (∀ l : Fin 3, chartFacet i l ∉ chartFacets 6 → _) ↔ _
  simp_rw [chartFacet_not_mem_fullMeasureChart i _ hi]
  constructor
  · intro h
    by_cases hI : i = 6
    · exact Or.inl hI
    · exact Or.inr (hC ▸ h 1 ⟨hI, rfl⟩)
  · rintro (h | h) l ⟨hne, rfl⟩
    · exact (hne h).elim
    · rwa [hC]

local instance fullMeasureChartBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance fullMeasureChartBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

/-- In the restricted coordinates on each sheet the omitted set has zero Haar measure. -/
theorem NormalizationRayZeroFrameData.ae_restrictionChart_symm_mem_fullMeasureChart
    {R : NormalizationExceptionalDivisorAtlas} {i : R.indices} (D : NormalizationRayZeroFrameData R i) :
    ∀ᵐ x : X ∂volume, D.restrictionChart.symm x ∈ toricRayZeroFullMeasureChart.source := by
  filter_upwards [Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure ℂ)) (0 : Fin 2) (0 : ℂ)] with x hx
  exact (toricRayZeroTangentMap_mem_fullMeasureChart_iff D.vertex D.index D.facet_eq x).mpr (Or.inr hx)

end

end Uniruledness.AbelianCover

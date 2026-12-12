import Uniruledness.AbelianCover.NormalizationCoordinateWallExceptionalPoints
import Uniruledness.AbelianCover.NormalizationCoordinateWallPeriod
import Uniruledness.AbelianCover.NormalizationDeckToricCurvature
import Uniruledness.AbelianCover.NormalizationQWallToricCurvature

/-!
# Periods on the deck translates of the Q wall
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup

local instance qWallDeckPeriodCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev L := normalizationQWallAffineLift
private abbrev Lg := normalizationQWallDeckAffineLift

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A translated parameter remains holomorphic in every containing chart. -/
theorem normalizationQWallDeckAffineLift_chart_analyticAt (g : G) (e : Fin 2) (j : Z) (z : ℂ)
    (hj : Lg g e z ∈ (c j).source) : AnalyticAt ℂ (c j ∘ Lg g e) z := by
  let i := L e z
  let U : ℂ → V := c i ∘ L e
  let P : V → V := c j ∘ (fun q : Z => g • q) ∘ (c i).symm
  have hi : L e z ∈ (c i).source := mem_chart_source V i
  have hJ : g • ((c i).symm (U z)) ∈ (c j).source := by
    change g • ((c i).symm (c i (L e z))) ∈ (c j).source
    rw [(c i).left_inv hi]
    exact hj
  have hU : AnalyticAt ℂ U z := normalizationQWallAffineLift_chart_analyticAt e i z hi
  have hP : AnalyticAt ℂ P (U z) :=
    (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j _ ((c i).map_source hi) hJ
  have hNear : P ∘ U =ᶠ[𝓝 z] c j ∘ Lg g e := by
    filter_upwards [(L e).continuous.continuousAt.eventually ((c i).open_source.eventually_mem hi)] with w hw
    change c j (g • ((c i).symm (c i (L e w)))) = c j (g • L e w)
    rw [(c i).left_inv hw]
  exact (hP.comp hU).congr hNear

/-- The de Rham period on a deck translate of the Q wall. -/
def normalizationQWallDeckDeRhamPeriod (g : G) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ :=
  normalizationWallDeRhamPeriodLinear (Lg g)
    (normalizationQWallDeckAffineLift_chart_analyticAt g) (normalizationQWallDeckAffineLift_inv g)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem deckArea_eq (g : G) (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ) (e : Fin 2) (z : ℂ) :
    normalizationWallAreaDensity (Lg g) η e z =
      normalizationWallAreaDensity L (atlasChartFormPullback c (fun q => g • q) id η) e z := by
  let i := L e z
  let j := Lg g e z
  let u : ℂ → V := c i ∘ L e
  let v : ℂ → V := c j ∘ Lg g e
  let P : V → V := c j ∘ (fun q : Z => g • q) ∘ (c i).symm
  have hi : L e z ∈ (c i).source := mem_chart_source V i
  have hAt : (c i).symm (u z) = L e z := (c i).left_inv hi
  have hU := normalizationQWallAffineLift_chart_analyticAt e i z hi
  have hJ : g • ((c i).symm (u z)) ∈ (c j).source := by
    rw [hAt]
    exact mem_chart_source V j
  have hP : AnalyticAt ℂ P (u z) :=
    (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j _ ((c i).map_source hi) hJ
  have hNear : v =ᶠ[𝓝 z] P ∘ u := by
    filter_upwards [(L e).continuous.continuousAt.eventually ((c i).open_source.eventually_mem hi)] with w hw
    change c j (g • L e w) = c j (g • ((c i).symm (c i (L e w))))
    rw [(c i).left_inv hw]
  have hValue : v z = P (u z) := hNear.eq_of_nhds
  have hD : fderiv ℝ v z = (fderiv ℝ P (u z)).comp (fderiv ℝ u z) :=
    (hNear.fderiv_eq (𝕜 := ℝ)).trans
      (fderiv_comp z (hP.differentiableAt.restrictScalars ℝ) (hU.differentiableAt.restrictScalars ℝ))
  have hIndex : id (g • ((c i).symm (u z))) = j := congrArg (fun q : Z => g • q) hAt
  change (η j (v z)).compContinuousLinearMap (fderiv ℝ v z) ![1, Complex.I] =
    ((atlasChartFormPullback c (fun q => g • q) id η i (u z)).compContinuousLinearMap
      (fderiv ℝ u z)) ![1, Complex.I]
  unfold atlasChartFormPullback HolomorphicAtlasMap.chartFormPullback
  rw [hIndex, hValue, hD]
  rfl

/-- Integrating on a translated Q wall integrates the deck pullback on the original wall. -/
theorem normalizationQWallDeckDeRhamPeriod_eq_pullback (g : G) (a : AtlasDeRhamTwo c A) :
    normalizationQWallDeckDeRhamPeriod g a = normalizationQWallDeRhamPeriod (normalizationDeck_deRhamPullback g a) := by
  refine Quotient.inductionOn a fun η => ?_
  change (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationWallAreaDensity (Lg g) η.val e z) =
    ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1,
      normalizationWallAreaDensity L (atlasChartFormPullback c (fun q => g • q) id η.val) e z
  apply Finset.sum_congr rfl
  intro e _
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  exact deckArea_eq g η.val e z

/-- Every translated Q wall has positive period against a Kähler class. -/
theorem normalizationQWallDeckDeRhamPeriod_pos (g : G) {a : AtlasDeRhamTwo c A} (ha : a ∈ kahlerChartClasses c A) :
    0 < normalizationQWallDeckDeRhamPeriod g a := by
  rw [normalizationQWallDeckDeRhamPeriod_eq_pullback]
  exact normalizationQWallDeRhamPeriod_pos_of_kahler (normalizationDeck_deRhamPullback_mem_kahler g ha)

/-- Every translated Q wall reads out the same toric period. -/
theorem normalizationQWallDeckDeRhamPeriod_toricDivisor (g : G) (D : Uniruledness.AppendixA.InvariantDivisor) :
    normalizationQWallDeckDeRhamPeriod g (normalizationToricDivisorCurvatureClassOrdinary D) =
      normalizationQWallDeRhamPeriod (normalizationToricDivisorCurvatureClassOrdinary D) := by
  exact (normalizationQWallDeckDeRhamPeriod_eq_pullback g _).trans
    (congrArg normalizationQWallDeRhamPeriod (normalizationDeck_deRhamPullback_toricDivisor g D))

end

end Uniruledness.AbelianCover

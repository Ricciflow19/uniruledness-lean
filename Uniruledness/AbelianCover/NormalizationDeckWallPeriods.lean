import Uniruledness.AbelianCover.NormalizationDeckDeRham
import Uniruledness.AbelianCover.NormalizationWallDeRhamPeriod

/-!
# Real de Rham periods on all lifted exceptional wall curves
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Metric Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup

local instance normalizationDeckWallPeriods_charted : ChartedSpace V Z :=
  normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

/-- The real cohomological period on the exceptional wall curve in
the sheet indexed by the deck transformation. -/
def normalizationExceptionalWallDeckDeRhamPeriod (g : G) : AtlasDeRhamTwo c A →ₗ[ℝ] ℝ :=
  normalizationExceptionalWallDeRhamPeriodLinear.comp (normalizationDeck_deRhamPullback g)

/-- Every Kähler class has positive period on each lifted wall curve. -/
theorem normalizationExceptionalWallDeckDeRhamPeriod_pos (g : G) {a : AtlasDeRhamTwo c A}
    (ha : a ∈ kahlerChartClasses c A) : 0 < normalizationExceptionalWallDeckDeRhamPeriod g a :=
  normalizationExceptionalWallDeRhamPeriod_pos_of_kahler (normalizationDeck_deRhamPullback_mem_kahler g ha)

/-- Evaluation of a chart two-form in the affine parameter of a deck-translated wall curve. -/
def normalizationExceptionalWallDeckAreaDensity
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ) (g : G) (e : Fin 2) (z : ℂ) : ℝ :=
  let L := normalizationExceptionalWallDeckAffineLift g e
  let j := L z
  let v := c j ∘ L
  (η j (v z)).compContinuousLinearMap (fderiv ℝ v z) ![1, Complex.I]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The area density on a translated wall equals the density of the
deck pullback on the original wall. -/
theorem normalizationExceptionalWallDeckAreaDensity_eq_pullback
    (η : Z → V → V [⋀^Fin 2]→L[ℝ] ℝ) (g : G) (e : Fin 2) (z : ℂ) :
    normalizationExceptionalWallDeckAreaDensity η g e z =
      normalizationExceptionalWallAreaDensity (atlasChartFormPullback c (fun q => g • q) id η) e z := by
  let L := normalizationExceptionalWallAffineLift e
  let Lg := normalizationExceptionalWallDeckAffineLift g e
  let i := L z
  let j := Lg z
  let u := c i ∘ L
  let v := c j ∘ Lg
  let P := c j ∘ (fun q : Z => g • q) ∘ (c i).symm
  have hi : L z ∈ (c i).source := mem_chart_source V i
  have hAt : (c i).symm (u z) = L z := (c i).left_inv hi
  have hU : AnalyticAt ℂ u z := normalizationExceptionalWallAffineLift_chart_analyticAt e i z hi
  have hJ : g • ((c i).symm (u z)) ∈ (c j).source := by
    rw [hAt]
    change Lg z ∈ (c j).source
    exact mem_chart_source V j
  have hP : AnalyticAt ℂ P (u z) :=
    (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j _ ((c i).map_source hi) hJ
  have hNear : v =ᶠ[𝓝 z] P ∘ u := by
    filter_upwards [L.continuous.continuousAt.eventually ((c i).open_source.eventually_mem hi)] with w hw
    change (c j) (g • L w) = (c j) (g • ((c i).symm ((c i) (L w))))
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

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The translated wall cohomology period is the sum of the actual
area integrals on its two affine unit disks. -/
theorem normalizationExceptionalWallDeckDeRhamPeriod_eq_integral (g : G) (η : closedChartTwoForms c A) :
    normalizationExceptionalWallDeckDeRhamPeriod g (Submodule.Quotient.mk η) =
      ∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1, normalizationExceptionalWallDeckAreaDensity η.val g e z := by
  change (∑ e : Fin 2, ∫ z in ball (0 : ℂ) 1,
    normalizationExceptionalWallAreaDensity (atlasChartFormPullback c (fun q => g • q) id η.val) e z) = _
  apply Finset.sum_congr rfl
  intro e _
  apply setIntegral_congr_fun measurableSet_ball
  intro z _
  exact (normalizationExceptionalWallDeckAreaDensity_eq_pullback η.val g e z).symm

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The average of the twenty-seven translated periods is the
original wall period of the deck-averaged class. -/
theorem normalizationExceptionalWallDeckDeRhamPeriod_average (a : AtlasDeRhamTwo c A) :
    normalizationExceptionalWallDeRhamPeriod (normalizationDeck_deRhamAverage a) =
      (1 / 27 : ℝ) * ∑ g : G, normalizationExceptionalWallDeckDeRhamPeriod g a := by
  have hCard : Fintype.card G = 27 := by
    rw [← Nat.card_eq_fintype_card]
    exact normalizationComplexDeckGroup_card
  change normalizationExceptionalWallDeRhamPeriodLinear (normalizationDeck_deRhamAverage a) = _
  unfold normalizationDeck_deRhamAverage
  rw [map_smul, map_sum, hCard, smul_eq_mul, one_div] <;> rfl

end

end Uniruledness.AbelianCover

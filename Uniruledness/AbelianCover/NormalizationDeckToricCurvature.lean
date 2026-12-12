import Uniruledness.AbelianCover.NormalizationDeckDeRham
import Uniruledness.AbelianCover.NormalizationExceptionalAmbientToricMetric

/-!
# Deck invariance of the real toric pullback classes
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup

local instance deckToricCurvatureCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev p := normalizationOrdinaryToricVertexData
private abbrev m := normalizationOrdinaryToricDivisorMetric
private abbrev τ (D : InvariantDivisor) := ToricVertexChartData.transition p D
private abbrev deck (g : G) (q : Z) := g • q

private theorem toricCoordinates_deck_eq (g : G) (i j : Z) (x : V)
    (hx : x ∈ (c i).target) (hj : deck g ((c i).symm x) ∈ (c j).source) :
    toricComplexVertexMap (p i).vertex ((p i).coordinates x) =
      toricComplexVertexMap (p j).vertex ((p j).coordinates (c j (deck g ((c i).symm x)))) := by
  have h₀ := (p i).projects x hx
  have h₁ := (p j).projects (c j (deck g ((c i).symm x))) ((c j).map_source hj)
  change toricComplexVertexMap (p j).vertex ((p j).coordinates (c j (deck g ((c i).symm x)))) =
    normalizationComplexProjection ((c j).symm (c j (deck g ((c i).symm x)))) at h₁
  rw [(c j).left_inv hj, normalizationComplexDeck_proj] at h₁
  exact h₀.trans h₁.symm

private def densityInChart (D : InvariantDivisor) (g : G) (i j : Z) (x : V) : ℝ :=
  (m D).density j (c j (deck g ((c i).symm x))) * Complex.normSq (τ D i j x)

private def deckDensity (D : InvariantDivisor) (g : G) (i : Z) (x : V) : ℝ :=
  densityInChart D g i (deck g ((c i).symm x)) x

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem deckDensity_eq_chart (D : InvariantDivisor) (g : G) (i j : Z) (x : V)
    (hx : x ∈ (c i).target) (hj : deck g ((c i).symm x) ∈ (c j).source) :
    deckDensity D g i x = densityInChart D g i j x := by
  let a := deck g ((c i).symm x)
  have ha : a ∈ (c a).source := mem_chart_source V a
  have h := toricComplexDivisorFrameChange_cocycle D (p i).vertex (p a).vertex (p j).vertex
    ((p i).coordinates x) ((p a).coordinates (c a a)) ((p j).coordinates (c j a))
    (toricCoordinates_deck_eq g i a x hx ha) (toricCoordinates_deck_eq g i j x hx hj)
  have hMetric := (m D).transition a j a ha hj
  change (m D).density a (c a a) * Complex.normSq (τ D i a x) =
    (m D).density j (c j a) * Complex.normSq (τ D i j x)
  refine (congrArg (fun r : ℝ => r * Complex.normSq (τ D i a x)) hMetric).trans ?_
  change _ = (m D).density j (c j a) * Complex.normSq
    (toricComplexDivisorFrameChange D (p i).vertex (p j).vertex ((p i).coordinates x))
  rw [h, map_mul, mul_assoc]
  rfl

private theorem deckToricFrame_analyticAt_ne_zero (D : InvariantDivisor) (g : G) (i j : Z) (x : V)
    (hx : x ∈ (c i).target) (hj : deck g ((c i).symm x) ∈ (c j).source) :
    AnalyticAt ℂ (τ D i j) x ∧ τ D i j x ≠ 0 := by
  obtain ⟨v, hv, _⟩ := toricComplexVertexMap_exists_overlapEvaluation (p i).vertex (p j).vertex
    ((p i).coordinates x) ((p j).coordinates (c j (deck g ((c i).symm x))))
    (toricCoordinates_deck_eq g i j x hx hj)
  obtain ⟨hA, hEq⟩ := toricComplexDivisorFrameChange_eq_evaluation D
    (p i).vertex (p j).vertex ((p i).coordinates x) v hv
  exact ⟨hA.comp ((p i).coordinates_analyticAt x hx), fun h =>
    (inv_ne_zero (((divisorUnitCocycle ℂ D).unit (p i).vertex (p j).vertex).isUnit.map v).ne_zero)
      (hEq.symm.trans h)⟩

private theorem deckDensity_eventuallyEq_chart (D : InvariantDivisor) (g : G) (i j : Z) (x : V)
    (hx : x ∈ (c i).target) (hj : deck g ((c i).symm x) ∈ (c j).source) :
    deckDensity D g i =ᶠ[𝓝 x] densityInChart D g i j := by
  have hCont : ContinuousAt (deck g ∘ (c i).symm) x :=
    (continuous_const_smul g).continuousAt.comp ((c i).symm.continuousAt hx)
  filter_upwards [(c i).open_target.eventually_mem hx,
    hCont.eventually ((c j).open_source.eventually_mem hj)] with y hy hj'
  exact deckDensity_eq_chart D g i j y hy hj'

set_option maxRecDepth 4096 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback by a deck map is a metric on the same toric pullback line bundle. -/
def normalizationDeckToricMetric (D : InvariantDivisor) (g : G) : ChartHermitianLineMetric c (τ D) where
  density := deckDensity D g
  smooth i := by
    intro x hx
    let j := deck g ((c i).symm x)
    have hj : deck g ((c i).symm x) ∈ (c j).source := mem_chart_source V j
    have hT := (normalizationDeck_holomorphicAtlasChartMap g).analyticAt i j x hx hj
    have hTReal : ContDiffAt ℝ ∞ (c j ∘ deck g ∘ (c i).symm) x :=
      (hT.contDiffAt : ContDiffAt ℂ ∞ _ _).restrict_scalars ℝ
    have hM := ((m D).smooth j).contDiffAt ((c j).open_target.mem_nhds ((c j).map_source hj))
    have hG := (deckToricFrame_analyticAt_ne_zero D g i j x hx hj).1
    have hGReal : ContDiffAt ℝ ∞ (τ D i j) x := (hG.contDiffAt : ContDiffAt ℂ ∞ _ _).restrict_scalars ℝ
    have hr := Complex.reCLM.contDiff.contDiffAt.comp x hGReal
    have hi := Complex.imCLM.contDiff.contDiffAt.comp x hGReal
    have hn : ContDiffAt ℝ ∞ (fun y => Complex.normSq (τ D i j y)) x := by
      simpa only [Complex.normSq_apply, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
        using (hr.mul hr).add (hi.mul hi)
    exact (((hM.comp x hTReal).mul hn).congr_of_eventuallyEq
      (deckDensity_eventuallyEq_chart D g i j x hx hj)).contDiffWithinAt
  positive i x hx := by
    let j := deck g ((c i).symm x)
    have hj : deck g ((c i).symm x) ∈ (c j).source := mem_chart_source V j
    exact mul_pos ((m D).positive j _ ((c j).map_source hj))
      (Complex.normSq_pos.mpr (deckToricFrame_analyticAt_ne_zero D g i j x hx hj).2)
  transition i j q hi hj := by
    let a := deck g q
    have ha : a ∈ (c a).source := mem_chart_source V a
    have haI : deck g ((c i).symm (c i q)) ∈ (c a).source := by
      rw [(c i).left_inv hi]
      exact ha
    have haJ : deck g ((c j).symm (c j q)) ∈ (c a).source := by
      rw [(c j).left_inv hj]
      exact ha
    have hProj := toricCoordinates_deck_eq g i a (c i q) ((c i).map_source hi) haI
    rw [(c i).left_inv hi] at hProj
    have hc := toricComplexDivisorFrameChange_cocycle D (p i).vertex (p j).vertex (p a).vertex
      ((p i).coordinates (c i q)) ((p j).coordinates (c j q)) ((p a).coordinates (c a a))
      (ToricVertexChartData.image_eq p i j q hi hj) hProj
    change τ D i a (c i q) = τ D j a (c j q) * τ D i j (c i q) at hc
    rw [deckDensity_eq_chart D g i a _ ((c i).map_source hi) haI,
      deckDensity_eq_chart D g j a _ ((c j).map_source hj) haJ]
    unfold densityInChart
    rw [(c i).left_inv hi, (c j).left_inv hj, hc, map_mul, mul_assoc]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The deck action fixes the analytic toric divisor classes. -/
theorem normalizationDeck_deRhamPullback_toricDivisor (g : G) (D : InvariantDivisor) :
    normalizationDeck_deRhamPullback g (normalizationToricDivisorCurvatureClassOrdinary D) =
      normalizationToricDivisorCurvatureClassOrdinary D := by
  let H := normalizationDeck_holomorphicAtlasChartMap g
  let hT := normalizationComplexPoints_chartTransition_analyticAt
  let hτ := ToricVertexChartData.transition_analyticAt_ne_zero p D
  let hDeriv := fun i j x hx => (hT i j x hx).differentiableAt.hasFDerivAt
  let hAn := fun i j x hx => (hτ i j x hx).1
  let hNe := fun i j x hx => (hτ i j x hx).2
  let η := normalizationOrdinaryToricDivisorCurvature D
  let ξ := chartHermitianLineMetricCurvature c A (τ D) hT hDeriv hAn hNe (normalizationDeckToricMetric D g)
  have hCurv : (Submodule.Quotient.mk ξ : AtlasDeRhamTwo c A) =
      Submodule.Quotient.mk η :=
    chartHermitianLineMetric_curvatureClass_eq c A (τ D) hT hDeriv hAn hNe
      (normalizationDeckToricMetric D g) (m D)
  rw [normalizationToricDivisorCurvatureClassOrdinary_eq_mk]
  -- Compare the pullback and the deck metric using their local frame formula.
  have hLocal : (normalizationDeck_deRhamPullback g (Submodule.Quotient.mk η) : AtlasDeRhamTwo c A) =
      Submodule.Quotient.mk ξ := by
    change Submodule.Quotient.mk
      (atlasClosedChartTwoFormsPullback (s := id) H hT (mem_chart_source V) η) = _
    rw [atlasDeRhamTwo_classes_eq_iff]
    refine ⟨0, fun i x hx => ?_⟩
    let j := deck g ((c i).symm x)
    let T := c j ∘ deck g ∘ (c i).symm
    have hj : deck g ((c i).symm x) ∈ (c j).source := mem_chart_source V j
    have hPos := (m D).positive j (T x) ((c j).map_source hj)
    have hS := (((m D).smooth j).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      ((c j).open_target.mem_nhds ((c j).map_source hj))
    have hG := deckToricFrame_analyticAt_ne_zero D g i j x hx hj
    have h := hermitianLineCurvature_pullback (T := T) (H.analyticAt i j x hx hj) hS hPos
      hG.1 hG.2 (deckDensity_eventuallyEq_chart D g i j x hx hj)
    change (hermitianLineCurvature ((m D).density j) (T x)).compContinuousLinearMap (fderiv ℝ T x) -
      hermitianLineCurvature (deckDensity D g i) x = extDeriv (0 : V → V [⋀^Fin 1]→L[ℝ] ℝ) x
    rw [h, sub_self, chartForm_extDeriv_zero]
  exact hLocal.trans hCurv

/-- Deck averaging fixes each toric divisor curvature class. -/
theorem normalizationDeck_deRhamAverage_toricDivisor (D : InvariantDivisor) :
    normalizationDeck_deRhamAverage (normalizationToricDivisorCurvatureClassOrdinary D) =
      normalizationToricDivisorCurvatureClassOrdinary D :=
  normalizationDeck_deRhamAverage_eq_self_of_fixed _ fun g => normalizationDeck_deRhamPullback_toricDivisor g D

end

end Uniruledness.AbelianCover

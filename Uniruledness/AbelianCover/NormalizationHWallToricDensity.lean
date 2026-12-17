import Uniruledness.AbelianCover.NormalizationHWallKahlerPeriod
import Uniruledness.AbelianCover.NormalizationHWallParameters
import Uniruledness.AbelianCover.NormalizationExceptionalAmbientToricMetric
import Uniruledness.AbelianCover.ToricWallComplexDivisorFrame
import Uniruledness.AbelianCover.HolomorphicAtlasLineCurvaturePullback

/-!
# Toric divisor metrics on the Fermat component in the two H-wall frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter LaurentPolynomial Set Uniruledness.AppendixA
open scoped BigOperators ContDiff Topology

noncomputable section

private abbrev E := fermatProjectiveComplexCurve
private abbrev V := Fin 3 → ℂ
private abbrev f := hWallFermatLift

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private abbrev d (j : R.indices) := (R.analyticChart j).chart
private abbrev v (j : R.indices) := R.toricVertexChartData j
private abbrev b (e : Fin 2) (q : E) := wallComplexAffineAxis 3 e (hWallFermatParameter e q)

private abbrev wallFrame (D : InvariantDivisor) (e : Fin 2) (j : R.indices) (q : E) :=
  toricComplexDivisorFrameChange D (wallChart 3 e) (v R j).vertex (b e q)

private def densityInChart (D : InvariantDivisor) (e : Fin 2) (j : R.indices) (q : E) : ℝ :=
  (R.toricDivisorMetric D).density j (d R j (f q)) * Complex.normSq (wallFrame R D e j q)

/-- The squared norm of the wall frame evaluated on the Fermat component. -/
def hWallToricDensity (D : InvariantDivisor) (e : Fin 2) (q : E) : ℝ :=
  densityInChart R D e (R.cover (f q)).choose q

private theorem chart_projects (e : Fin 2) (q : E) (hE : q ∈ hWallFermatParameterDomain e)
    (j : R.indices) (hj : f q ∈ (d R j).source) :
    toricComplexVertexMap (wallChart 3 e) (b e q) =
      toricComplexVertexMap (v R j).vertex ((v R j).coordinates (d R j (f q))) := by
  have h := (v R j).projects (d R j (f q)) ((d R j).map_source hj)
  change toricComplexVertexMap (v R j).vertex ((v R j).coordinates (d R j (f q))) =
    normalizationComplexProjection ((d R j).symm (d R j (f q))) at h
  rw [(d R j).left_inv hj, hWallFermatLift_projection e q hE] at h
  exact h.symm

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem density_eq_chart (D : InvariantDivisor) (e : Fin 2) (q : E)
    (hE : q ∈ hWallFermatParameterDomain e)
    (j : R.indices) (hj : f q ∈ (d R j).source) :
    R.hWallToricDensity D e q = densityInChart R D e j q := by
  let a := (R.cover (f q)).choose
  have ha : f q ∈ (d R a).source := (R.cover (f q)).choose_spec
  have h := toricComplexDivisorFrameChange_cocycle D (wallChart 3 e) (v R a).vertex (v R j).vertex (b e q)
    ((v R a).coordinates (d R a (f q))) ((v R j).coordinates (d R j (f q)))
    (R.chart_projects e q hE a ha) (R.chart_projects e q hE j hj)
  have hMetric := (R.toricDivisorMetric D).transition a j (f q) ha hj
  change (R.toricDivisorMetric D).density a (d R a (f q)) =
    (R.toricDivisorMetric D).density j (d R j (f q)) *
      Complex.normSq (toricComplexDivisorFrameChange D (v R a).vertex (v R j).vertex
        ((v R a).coordinates (d R a (f q)))) at hMetric
  change (R.toricDivisorMetric D).density a (d R a (f q)) * Complex.normSq (wallFrame R D e a q) = _
  rw [hMetric]
  unfold densityInChart
  change _ = (R.toricDivisorMetric D).density j (d R j (f q)) * Complex.normSq
    (toricComplexDivisorFrameChange D (wallChart 3 e) (v R j).vertex (b e q))
  rw [h, map_mul, mul_assoc]

private theorem frame_at (D : InvariantDivisor) (e : Fin 2) (q : E)
    (hE : q ∈ hWallFermatParameterDomain e) (j : R.indices) (hj : f q ∈ (d R j).source) :
    AnalyticAt ℂ (toricComplexDivisorFrameChange D (wallChart 3 e) (v R j).vertex) (b e q) ∧
      wallFrame R D e j q ≠ 0 := by
  obtain ⟨a, ha, _⟩ := toricComplexVertexMap_exists_overlapEvaluation (wallChart 3 e) (v R j).vertex (b e q)
    ((v R j).coordinates (d R j (f q))) (R.chart_projects e q hE j hj)
  obtain ⟨hG, hE'⟩ := toricComplexDivisorFrameChange_eq_evaluation D (wallChart 3 e) (v R j).vertex (b e q) a ha
  exact ⟨hG, fun h =>
    (inv_ne_zero (((divisorUnitCocycle ℂ D).unit (wallChart 3 e) (v R j).vertex).isUnit.map a).ne_zero)
      (hE'.symm.trans h)⟩

theorem hWallToricDensity_pos (D : InvariantDivisor) (e : Fin 2) (q : E)
    (hE : q ∈ hWallFermatParameterDomain e) : 0 < R.hWallToricDensity D e q := by
  let j := (R.cover (f q)).choose
  have hj : f q ∈ (d R j).source := (R.cover (f q)).choose_spec
  exact mul_pos ((R.toricDivisorMetric D).positive j _ ((d R j).map_source hj))
    (Complex.normSq_pos.mpr (R.frame_at D e q hE j hj).2)

private theorem localFrame_data (D : InvariantDivisor) (T : FermatProjectiveTranslationChart)
    (e : Fin 2) (x : ℂ) (hx : x ∈ T.chart.target) (he : T.chart.symm x ∈ hWallFermatParameterDomain e)
    (j : R.indices) (hj : f (T.chart.symm x) ∈ (d R j).source) :
    AnalyticAt ℂ (wallFrame R D e j ∘ T.chart.symm) x ∧
      wallFrame R D e j (T.chart.symm x) ≠ 0 ∧
      (R.hWallToricDensity D e ∘ T.chart.symm) =ᶠ[𝓝 x] densityInChart R D e j ∘ T.chart.symm := by
  let q := T.chart.symm x
  obtain ⟨hE, hT⟩ := hWallFermatParameter_analyticAt T x hx e he
  obtain ⟨hG, hNZ⟩ := R.frame_at D e q he j hj
  have hAxis : AnalyticAt ℂ (b e ∘ T.chart.symm) x :=
    AnalyticAt.comp (f := hWallFermatParameter e ∘ T.chart.symm) (g := (wallComplexAffineAxis 3 e : ℂ → V))
      ((wallComplexAffineAxis 3 e).analyticAt (hWallFermatParameter e q)) hT
  refine ⟨AnalyticAt.comp (f := b e ∘ T.chart.symm)
    (g := toricComplexDivisorFrameChange D (wallChart 3 e) (v R j).vertex) hG hAxis, hNZ, ?_⟩
  have hp := hWallFermatLift_continuous.continuousAt.comp (T.chart.symm.continuousAt hx)
  filter_upwards [hE, hp.eventually ((d R j).open_source.eventually_mem hj)] with w we wj
  exact R.density_eq_chart D e (T.chart.symm w) we j wj

set_option backward.isDefEq.respectTransparency false in
theorem hWallToricDensity_contDiffAt (D : InvariantDivisor) (T : FermatProjectiveTranslationChart)
    (e : Fin 2) (x : ℂ) (hx : x ∈ T.chart.target) (he : T.chart.symm x ∈ hWallFermatParameterDomain e) :
    ContDiffAt ℝ ∞ (R.hWallToricDensity D e ∘ T.chart.symm) x := by
  let j := (R.cover (f (T.chart.symm x))).choose
  have hj : f (T.chart.symm x) ∈ (d R j).source := (R.cover _).choose_spec
  let P := d R j ∘ f ∘ T.chart.symm
  have hP : ContDiffAt ℝ ∞ P x :=
    ((hWallFermatLift_chart_analyticAt T (R.analyticChart j) x hx hj).contDiffAt :
      ContDiffAt ℂ ∞ P x).restrict_scalars ℝ
  have hMt := ((R.toricDivisorMetric D).smooth j).contDiffAt
    ((d R j).open_target.mem_nhds ((d R j).map_source hj))
  obtain ⟨ha, _, hNear⟩ := R.localFrame_data D T e x hx he j hj
  exact ((hMt.comp x hP).mul (normSq_contDiff_comp_of_analyticAt ha)).congr_of_eventuallyEq hNear

/-- The exponent of a toric line on the H wall. -/
def hWallToricDegree (D : InvariantDivisor) : ℤ :=
  ∑ a, D a * (indexedWallRelation 3).coefficient a

theorem hWallToricDegree_eq_z (D : InvariantDivisor) :
    hWallToricDegree D = (classCoordinates D).z := by
  have h := wallCombinationDegree_eq_pairing ℂ D 3
  rw [wallNumericalClass_eq_curveClass, toricCoordinateWall_H_degrees] at h
  simpa [hWallToricDegree, wallCombinationDegree, wallBoundaryDegree_eq_coefficient, Ray.dot] using h

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
theorem hWallToricDensity_transition (D : InvariantDivisor) (q : E)
    (h₀ : q ∈ hWallFermatParameterDomain 0) (h₁ : q ∈ hWallFermatParameterDomain 1) :
    R.hWallToricDensity D 1 q = R.hWallToricDensity D 0 q *
      Complex.normSq (hWallFermatParameter 0 q ^ hWallToricDegree D) := by
  let t := hWallFermatParameter 0 q
  have ht : t ≠ 0 := div_ne_zero h₁ h₀
  let j := (R.cover (f q)).choose
  have hj : f q ∈ (d R j).source := (R.cover (f q)).choose_spec
  let Y := (v R j).coordinates (d R j (f q))
  have hLeft := R.chart_projects 0 q h₀ j hj
  have hRight := R.chart_projects 1 q h₁ j hj
  have h := toricComplexDivisorFrameChange_cocycle D (wallChart 3 0) (wallChart 3 1) (v R j).vertex
    (b 0 q) (b 1 q) Y (hLeft.trans hRight.symm) hLeft
  change wallFrame R D 0 j q = wallFrame R D 1 j q *
    toricComplexDivisorFrameChange D (wallChart 3 0) (wallChart 3 1) (wallComplexAffineAxis 3 0 t) at h
  rw [toricComplexDivisorFrameChange_wall D 3 t ht, divisorWallLaurentFrame_eq_T] at h
  have hLaurent : complexLaurentValue (LaurentPolynomial.T (hWallToricDegree D)) t =
      t ^ hWallToricDegree D := by
    simpa only [map_one, one_mul] using complexLaurentValue_monomial (1 : ℂ) (hWallToricDegree D) t
  change wallFrame R D 0 j q = wallFrame R D 1 j q *
    (complexLaurentValue (LaurentPolynomial.T (hWallToricDegree D)) t)⁻¹ at h
  rw [hLaurent] at h
  have hEq : wallFrame R D 1 j q = wallFrame R D 0 j q * t ^ hWallToricDegree D := by
    rw [h, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ ht), mul_one]
  rw [R.density_eq_chart D 1 q h₁ j hj, R.density_eq_chart D 0 q h₀ j hj]
  unfold densityInChart
  rw [hEq, map_mul, mul_assoc]

section Period

variable (F : FermatCurveIntegrationAtlas)

/-- A representative of the toric curvature pulled back to the Fermat component. -/
def hWallToricPullbackForm (D : InvariantDivisor) :
    closedChartTwoForms F.chart (holomorphicAtlasDerivative F.chart) :=
  let hMap := F.hWall_holomorphicAtlasMap R.analyticChart
  let hT := FermatCurveIntegrationAtlas.hWall_chartTransition_analyticAt R.analyticChart
  let A := holomorphicAtlasDerivative (d R)
  let g := ToricVertexChartData.transition R.toricVertexChartData D
  let hg := ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData D
  let β := chartHermitianLineMetricCurvature (d R) A g hT
    (fun a b y hy => (hT a b y hy).differentiableAt.hasFDerivAt)
    (fun a b y hy => (hg a b y hy).1) (fun a b y hy => (hg a b y hy).2) (R.toricDivisorMetric D)
  HolomorphicAtlasMap.closedChartTwoFormsPullback hMap F.transition_analyticAt hT
    (fun q => (R.cover q).choose_spec) β

theorem hWallPullback_adaptedToricDivisorCurvatureClass_mk (D : InvariantDivisor) :
    F.hWallPullback R.analyticChart R.cover (R.adaptedToricDivisorCurvatureClass D) =
      Submodule.Quotient.mk (R.hWallToricPullbackForm F D) :=
  rfl

/-- The H-wall pullback curvature in either of the two toric frames. -/
theorem pullback_toricCurvature_apply (D : InvariantDivisor)
    (i : F.indices) (e : Fin 2) (x : ℂ) (hx : x ∈ (F.chart i).target)
    (he : (F.chart i).symm x ∈ hWallFermatParameterDomain e) :
    (R.hWallToricPullbackForm F D).val i x =
      hermitianLineCurvature (R.hWallToricDensity D e ∘ (F.chart i).symm) x := by
  let j := (R.cover (f ((F.chart i).symm x))).choose
  have hj : f ((F.chart i).symm x) ∈ (d R j).source := (R.cover _).choose_spec
  obtain ⟨ha, ha₀, hNear⟩ := R.localFrame_data D (F.analysisChart i) e x hx he j hj
  let hg := ToricVertexChartData.transition_analyticAt_ne_zero R.toricVertexChartData D
  exact HolomorphicAtlasMap.pullback_lineCurvature_in_frame
    (F.hWall_holomorphicAtlasMap R.analyticChart) F.transition_analyticAt
    (FermatCurveIntegrationAtlas.hWall_chartTransition_analyticAt R.analyticChart) (fun q => (R.cover q).choose_spec)
    (fun a b y hy => (hg a b y hy).1) (fun a b y hy => (hg a b y hy).2) (R.toricDivisorMetric D)
    i j x hx hj (R.hWallToricDensity D e ∘ (F.chart i).symm)
    (wallFrame R D e j ∘ (F.chart i).symm) ha ha₀ hNear

end Period

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover

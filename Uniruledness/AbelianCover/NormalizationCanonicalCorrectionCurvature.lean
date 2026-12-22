import Uniruledness.AbelianCover.NormalizationCanonicalCorrectionAtlas
import Uniruledness.AbelianCover.HermitianLineCurvatureClassFrame

/-!
# Curvature of the evaluated canonical Cartier correction
-/

namespace Uniruledness.AbelianCover

open Filter Set Uniruledness.AppendixA
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

local instance correction_projectiveHausdorff (I : Type) [Fintype I] :
    T2Space (ℙ ℂ (I → ℂ)) := complexProjectivization_t2Space I

local instance correction_charted : ChartedSpace V Z := normalizationCanonicalCorrectionChartedSpace

local instance correction_realAnalytic : IsManifold (𝓘(ℝ, V)) ω Z :=
  normalizationCanonicalCorrectionAtlas_isRealManifold

local instance correction_realSmooth : IsManifold (𝓘(ℝ, V)) ∞ Z :=
  IsManifold.of_le (n := ω) le_top

private abbrev C := normalizationCanonicalCorrectionChart
private abbrev c (i : Z) := chartAt V i
private abbrev A (i j : Z) (x : V) := fderiv ℂ ((c i).symm.trans (c j)) x

/-- Canonical cube transitions on the restricted analytic charts. -/
def normalizationCorrectionAnalyticCubeTransition (i j : Z) (x : V) : ℂ :=
  ((complexChartTransitionMatrix ((c i).symm.trans (c j)) x).det⁻¹) ^ 3

/-- The algebraic canonical cube transition evaluated in the
underlying toric coordinates and pulled back to the normalization. -/
def normalizationCorrectionCartierCubeTransition (i j : Z) (x : V) : ℂ :=
  toricComplexCanonicalCubeCartierFrameChange (C i).ambient.baseIndex (C j).ambient.baseIndex
    (normalizationChartVertexProjection (C i).ambient x)

private theorem correctionAnalyticDet_ne_zero (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    (complexChartTransitionMatrix ((c i).symm.trans (c j)) x).det ≠ 0 := by
  let T := (c i).symm.trans (c j)
  exact complexChartTransitionMatrix_det_ne_zero T x hx
    (normalizationCanonicalCorrectionCharts_transition_analyticAt i j x hx).differentiableAt
    (normalizationCanonicalCorrectionCharts_transition_analyticAt j i (T x) (T.map_source hx)).differentiableAt

private theorem correctionAnalyticCube_analyticAt (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ (normalizationCorrectionAnalyticCubeTransition i j) x :=
  ((complexChartTransitionMatrix_det_analyticAt
    (normalizationCanonicalCorrectionCharts_transition_analyticAt i j x hx)).inv
    (correctionAnalyticDet_ne_zero i j x hx)).pow 3

private theorem correctionAnalyticCube_ne_zero (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    normalizationCorrectionAnalyticCubeTransition i j x ≠ 0 :=
  pow_ne_zero 3 (inv_ne_zero (correctionAnalyticDet_ne_zero i j x hx))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 18000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem correctionCartierCube_analyticAt_ne_zero (i j : Z) (x : V)
    (hx : x ∈ ((c i).symm.trans (c j)).source) :
    AnalyticAt ℂ (normalizationCorrectionCartierCubeTransition i j) x ∧
      normalizationCorrectionCartierCubeTransition i j x ≠ 0 := by
  let B := (C i).ambient
  let D := (C j).ambient
  let P := normalizationChartVertexProjection B
  let Q := normalizationChartVertexProjection D
  let T := (c i).symm.trans (c j)
  have hSrc : x ∈ (C i).chart.target ∧ B.chart.symm x ∈ (C j).chart.source := hx
  have hI : x ∈ B.chart.target := (C i).domain_subset ((C i).target_subset_domain hSrc.1)
  have hJ : T x ∈ D.chart.target := (C j).domain_subset ((C j).target_subset_domain (T.map_source hx).1)
  have hBase : toricComplexVertexMap B.baseIndex (P x) = toricComplexVertexMap D.baseIndex (Q (T x)) := by
    rw [normalizationChartVertexProjection_vertexMap B x hI, normalizationChartVertexProjection_vertexMap D (T x) hJ]
    exact congrArg normalizationComplexProjection (D.chart.left_inv ((C j).source_subset_ambient hSrc.2)).symm
  obtain ⟨e, he, _⟩ := toricComplexVertexMap_exists_overlapEvaluation B.baseIndex D.baseIndex (P x) (Q (T x)) hBase
  obtain ⟨hA, hE⟩ := toricComplexCanonicalCubeCartierFrameChange_eq_evaluation B.baseIndex D.baseIndex (P x) e he
  refine ⟨hA.comp (normalizationChartVertexProjection_analyticAt B x hI), ?_⟩
  change toricComplexCanonicalCubeCartierFrameChange B.baseIndex D.baseIndex (P x) ≠ 0
  rw [hE]
  exact inv_ne_zero ((toricCanonicalCubeCartierOverlapUnit B.baseIndex D.baseIndex).isUnit.map e).ne_zero

set_option maxRecDepth 3072 in
set_option maxHeartbeats 21000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The holomorphic branch correction factors identify the Hermitian
transition norms of the analytic canonical cube and the Cartier cube. -/
theorem normalizationCorrectionCube_frameNormEq (i j p : Z)
    (hi : p ∈ (c i).source) (hj : p ∈ (c j).source) :
    Complex.normSq (normalizationCorrectionAnalyticCubeTransition i j (c i p) * (C i).factor (c i p)) =
      Complex.normSq ((C j).factor (c j p) * normalizationCorrectionCartierCubeTransition i j (c i p)) := by
  let B := (C i).ambient
  let D := (C j).ambient
  let T := B.chart.symm.trans D.chart
  let x := c i p
  have hAt : B.chart.symm x = p := (c i).left_inv hi
  have hTx : T x = c j p := congrArg D.chart hAt
  have hI : x ∈ (C i).domain := (C i).target_subset_domain ((c i).map_source hi)
  have hJ : T x ∈ (C j).domain := hTx.symm ▸ (C j).target_subset_domain ((c j).map_source hj)
  have hx : x ∈ T.source := by
    change x ∈ B.chart.target ∧ B.chart.symm x ∈ D.chart.source
    rw [hAt]
    exact ⟨(C i).domain_subset hI, (C j).source_subset_ambient hj⟩
  have h₁ := ((C i).open_domain.eventually_mem hI).mono (C i).jacobian_factor
  have h₂ := ((C j).open_domain.eventually_mem hJ).mono (C j).jacobian_factor
  have h := (normalizationCanonicalCubeBranchCorrection_changeFrame B D x hx (C i).factor (C j).factor
    ((C i).factor_analytic x hI).continuousAt ((C j).factor_analytic (T x) hJ).continuousAt h₁ h₂).2.2.2.2
  rw [hTx] at h
  exact h

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic canonical cube carries a smooth positive Hermitian
reference metric in the correction atlas. -/
def normalizationCorrectionAnalyticCubeMetric :
    ChartHermitianLineMetric c normalizationCorrectionAnalyticCubeTransition where
  density := (exists_smoothCanonicalCubeReferenceDensity normalizationCanonicalCorrectionCharts_transition_analyticAt).choose
  smooth := (exists_smoothCanonicalCubeReferenceDensity normalizationCanonicalCorrectionCharts_transition_analyticAt).choose_spec.1
  positive := (exists_smoothCanonicalCubeReferenceDensity normalizationCanonicalCorrectionCharts_transition_analyticAt).choose_spec.2.1
  transition := (exists_smoothCanonicalCubeReferenceDensity normalizationCanonicalCorrectionCharts_transition_analyticAt).choose_spec.2.2

/-- The analytic canonical cube metric in the algebraic Cartier frames. -/
def normalizationCorrectionCartierCubeMetric :
    ChartHermitianLineMetric c normalizationCorrectionCartierCubeTransition :=
  normalizationCorrectionAnalyticCubeMetric.changeFrameNormSq
    (fun i x hx => (C i).factor_analytic x ((C i).target_subset_domain hx))
    (fun i x hx => (C i).factor_ne_zero x ((C i).target_subset_domain hx))
    normalizationCorrectionCube_frameNormEq

private theorem correctionChart_hasFDerivAt (i j : Z) (x : V) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    HasFDerivAt ((c i).symm.trans (c j)) (A i j x) x :=
  (normalizationCanonicalCorrectionCharts_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt

/-- The analytic canonical cube curvature class in the correction atlas. -/
def normalizationCorrectionAnalyticCubeCurvatureClass : AtlasDeRhamTwo c A :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A normalizationCorrectionAnalyticCubeTransition
    normalizationCanonicalCorrectionCharts_transition_analyticAt correctionChart_hasFDerivAt
    correctionAnalyticCube_analyticAt correctionAnalyticCube_ne_zero normalizationCorrectionAnalyticCubeMetric)

/-- The curvature class obtained from the algebraic canonical cube Cartier data. -/
def normalizationCorrectionCartierCubeCurvatureClass : AtlasDeRhamTwo c A :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature c A normalizationCorrectionCartierCubeTransition
    normalizationCanonicalCorrectionCharts_transition_analyticAt correctionChart_hasFDerivAt
    (fun i j x hx => (correctionCartierCube_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (correctionCartierCube_analyticAt_ne_zero i j x hx).2)
    normalizationCorrectionCartierCubeMetric)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The analytic canonical cube and its algebraic Cartier
description have equal real curvature classes in the correction atlas. -/
theorem normalizationCorrectionCartierCubeCurvatureClass_eq :
    normalizationCorrectionCartierCubeCurvatureClass = normalizationCorrectionAnalyticCubeCurvatureClass :=
  chartHermitianLineMetric_curvatureClass_eq_of_changeFrameNormSq A
    normalizationCanonicalCorrectionCharts_transition_analyticAt correctionChart_hasFDerivAt
    correctionAnalyticCube_analyticAt correctionAnalyticCube_ne_zero
    (fun i j x hx => (correctionCartierCube_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (correctionCartierCube_analyticAt_ne_zero i j x hx).2)
    (fun i x hx => (C i).factor_analytic x ((C i).target_subset_domain hx))
    (fun i x hx => (C i).factor_ne_zero x ((C i).target_subset_domain hx))
    normalizationCorrectionCube_frameNormEq normalizationCorrectionAnalyticCubeMetric
    normalizationCorrectionCartierCubeMetric

end

end Uniruledness.AbelianCover

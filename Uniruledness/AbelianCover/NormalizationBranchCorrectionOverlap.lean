import Uniruledness.AbelianCover.AnalyticCubicCanonicalJacobian
import Uniruledness.AbelianCover.CanonicalCubeBranchCorrectionTransition
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedCovering
import Uniruledness.AbelianCover.ToricCanonicalCubeCartierNorm

/-!
# The analytic canonical branch correction on actual chart overlaps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Uniruledness.AppendixA
open scoped BigOperators Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints

/-- The normalization projection written in the toric coordinates
recorded by an analytic normalization chart. -/
def normalizationChartVertexProjection (C : NormalizationComplexAnalyticChart) : V → V :=
  toricComplexVertexChart C.baseIndex ∘ normalizationComplexProjection ∘ C.chart.symm

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base map recorded in the normalization chart is the
parametrization of its toric vertex chart. -/
theorem normalizationChart_baseChart_eq_vertexMap (C : NormalizationComplexAnalyticChart) :
    C.baseChart = toricComplexVertexMap C.baseIndex := by
  funext v
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv ToricHomogeneousIndex).injective
  exact Subtype.ext ((C.baseChart_schemePoint v).symm.trans (toricComplexVertexMap_schemePoint C.baseIndex v))

private theorem normalizationChartVertexProjection_eq_decode (C : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ C.chart.target) : normalizationChartVertexProjection C x = (C.decode x).1 := by
  change toricComplexVertexChart C.baseIndex (normalizationComplexProjection (C.chart.symm x)) = _
  rw [C.base_coordinate x hx, normalizationChart_baseChart_eq_vertexMap, toricComplexVertexChart_apply_vertexMap]

/-- The chart projection is holomorphic throughout the normalization chart. -/
theorem normalizationChartVertexProjection_analyticAt (C : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ C.chart.target) : AnalyticAt ℂ (normalizationChartVertexProjection C) x := by
  let P : V × V →L[ℂ] V := ContinuousLinearMap.fst ℂ V V
  have hD : AnalyticAt ℂ (fun y => (C.decode y).1) x :=
    (P.analyticAt (C.decode x)).comp (C.decode_analytic x hx)
  exact hD.congr
    ((C.chart.open_target.eventually_mem hx).mono fun y hy => (normalizationChartVertexProjection_eq_decode C y hy).symm)

/-- The projected point in the chart equals the actual projection
under the toric vertex parametrization. -/
theorem normalizationChartVertexProjection_vertexMap (C : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ C.chart.target) :
    toricComplexVertexMap C.baseIndex (normalizationChartVertexProjection C x) =
      normalizationComplexProjection (C.chart.symm x) := by
  rw [normalizationChartVertexProjection_eq_decode C x hx, C.base_coordinate x hx,
    normalizationChart_baseChart_eq_vertexMap]

/-- The product of the four branch equations in a toric vertex chart. -/
def toricBranchEquationProduct (i : MaximalChart) (v : V) : ℂ :=
  ∏ b : Fin 4, MvPolynomial.aeval v (hBranchPolynomialSection ℂ i b)

private def unramifiedChartCoordinates (C : NormalizationComplexAnalyticChart) : Set V :=
  C.chart.target ∩ (normalizationComplexProjection ∘ C.chart.symm) ⁻¹' toricComplexBranchComplement

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationChart_nonempty_unramified_near (C : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ C.chart.target) : x ∈ closure (unramifiedChartCoordinates C) := by
  rw [mem_closure_iff]
  intro U hU hX
  let W := C.chart.symm '' (U ∩ C.chart.target)
  have hW : IsOpen W := C.chart.symm.isOpen_image_of_subset_source (hU.inter C.chart.open_target)
    inter_subset_right
  have hw : C.chart.symm x ∈ W := ⟨x, ⟨hX, hx⟩, rfl⟩
  obtain ⟨p, hp, hP⟩ := normalizationComplexUnramified_dense.inter_open_nonempty W hW ⟨_, hw⟩
  obtain ⟨y, ⟨hy, hY⟩, rfl⟩ := hp
  exact ⟨y, hy, hY, hP⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local analytic correction factors satisfy the change-of-frame
identity with the evaluated branch Cartier unit on every common chart. -/
theorem normalizationCanonicalCubeBranchCorrection_changeFrame
    (C D : NormalizationComplexAnalyticChart) (x : V) (hx : x ∈ (C.chart.symm.trans D.chart).source)
    (u v : V → ℂ) (hu : ContinuousAt u x) (hv : ContinuousAt v ((C.chart.symm.trans D.chart) x))
    (h₁ : ∀ᶠ y in 𝓝 x, (complexChartTransitionMatrix (normalizationChartVertexProjection C) y).det ^ 3 =
      u y * toricBranchEquationProduct C.baseIndex (normalizationChartVertexProjection C y) ^ 2)
    (h₂ : ∀ᶠ y in 𝓝 ((C.chart.symm.trans D.chart) x),
      (complexChartTransitionMatrix (normalizationChartVertexProjection D) y).det ^ 3 =
        v y * toricBranchEquationProduct D.baseIndex (normalizationChartVertexProjection D y) ^ 2) :
    let T := C.chart.symm.trans D.chart
    let P := normalizationChartVertexProjection C
    let Q := normalizationChartVertexProjection D
    let S := (toricComplexVertexChart C.baseIndex).symm.trans (toricComplexVertexChart D.baseIndex)
    let m := toricComplexBranchFrameChange C.baseIndex D.baseIndex
    AnalyticAt ℂ m (P x) ∧ m (P x) ≠ 0 ∧
      (∀ b, MvPolynomial.aeval (P x) (hBranchPolynomialSection ℂ C.baseIndex b) =
        m (P x) * MvPolynomial.aeval (Q (T x)) (hBranchPolynomialSection ℂ D.baseIndex b)) ∧
      (((complexChartTransitionMatrix T x).det⁻¹) ^ 3 * u x =
        v (T x) * (((complexChartTransitionMatrix S (P x)).det⁻¹) ^ 3 * ((m (P x))⁻¹) ^ 8)) ∧
      Complex.normSq (((complexChartTransitionMatrix T x).det⁻¹) ^ 3 * u x) =
        Complex.normSq (v (T x) * toricComplexCanonicalCubeCartierFrameChange C.baseIndex D.baseIndex (P x)) := by
  let T := C.chart.symm.trans D.chart
  let P := normalizationChartVertexProjection C
  let Q := normalizationChartVertexProjection D
  let S := (toricComplexVertexChart C.baseIndex).symm.trans (toricComplexVertexChart D.baseIndex)
  have hSrc : x ∈ C.chart.target ∧ C.chart.symm x ∈ D.chart.source := hx
  have hT : AnalyticAt ℂ T x := C.transition_analyticAt D x hSrc.1 hSrc.2
  have hP : AnalyticAt ℂ P x := normalizationChartVertexProjection_analyticAt C x hSrc.1
  have hQ : AnalyticAt ℂ Q (T x) := normalizationChartVertexProjection_analyticAt D (T x) (T.map_source hx).1
  have hProjEq (y : V) (hy : y ∈ T.source) :
      toricComplexVertexMap C.baseIndex (P y) = toricComplexVertexMap D.baseIndex (Q (T y)) := by
    rw [normalizationChartVertexProjection_vertexMap C y hy.1,
      normalizationChartVertexProjection_vertexMap D (T y) (T.map_source hy).1]
    exact congrArg normalizationComplexProjection (D.chart.left_inv hy.2).symm
  have hBaseRegion : P x ∈ S.source := by
    constructor
    · rw [← toricComplexVertexChart_apply_vertexMap C.baseIndex (P x)]
      apply (toricComplexVertexChart C.baseIndex).map_source
      rw [toricComplexVertexChart_source]
      exact mem_range_self _
    · change toricComplexVertexMap C.baseIndex (P x) ∈ (toricComplexVertexChart D.baseIndex).source
      rw [hProjEq x hx, toricComplexVertexChart_source]
      exact mem_range_self (Q (T x))
  have hS : AnalyticAt ℂ S (P x) := toricComplexVertexChart_transition_analyticAt _ _ _ hBaseRegion
  have hMap : Q ∘ T =ᶠ[𝓝 x] S ∘ P := by
    filter_upwards [T.open_source.eventually_mem hx] with y hy
    change Q (T y) = toricComplexVertexChart D.baseIndex (toricComplexVertexMap C.baseIndex (P y))
    rw [hProjEq y hy, toricComplexVertexChart_apply_vertexMap]
  let m := toricComplexBranchFrameChange C.baseIndex D.baseIndex
  let hm := toricComplexBranchFrameChange_spec C.baseIndex D.baseIndex
  obtain ⟨hM, hm₀, hmEq⟩ := hm (P x) (Q (T x)) (hProjEq x hx)
  let U := unramifiedChartCoordinates C
  have hB : ∀ᶠ y in 𝓝[U] x, toricBranchEquationProduct C.baseIndex (P y) =
      (m (P y)) ^ 4 * toricBranchEquationProduct D.baseIndex (Q (T y)) ∧
      toricBranchEquationProduct D.baseIndex (Q (T y)) ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (T.open_source.eventually_mem hx), self_mem_nhdsWithin] with y hy hU
    have hEq := (hm (P y) (Q (T y)) (hProjEq y hy)).2.2
    have hD : toricComplexVertexMap D.baseIndex (Q (T y)) ∈ toricComplexBranchComplement := by
      rw [← hProjEq y hy, normalizationChartVertexProjection_vertexMap C y hy.1]
      exact hU.2
    refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun b _ =>
      (toricComplexBranchComplement_chart D.baseIndex _ (toricComplexVertexMap_schemePoint D.baseIndex) _).mp hD b⟩
    simp only [toricBranchEquationProduct, hEq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have hClear := canonicalCubeBranchCorrection_overlap (D := U)
    (normalizationChart_nonempty_unramified_near C x hSrc.1) hP hQ hT hS hu hv
    (hM.continuousAt.comp hP.continuousAt) hMap (mem_nhdsWithin_of_mem_nhds h₁)
    (mem_nhdsWithin_of_mem_nhds (hT.continuousAt.eventually h₂)) hB
  have hT₀ := complexChartTransitionMatrix_det_ne_zero T x hx hT.differentiableAt
    (D.transition_analyticAt C (T x) (T.map_source hx).1 (T.map_source hx).2).differentiableAt
  have hS₀ := complexChartTransitionMatrix_det_ne_zero S (P x) hBaseRegion hS.differentiableAt
    (toricComplexVertexChart_transition_analyticAt _ _ _ (S.map_source hBaseRegion)).differentiableAt
  have hFrame := canonicalCubeBranchCorrection_changeFrame hT₀ hS₀ hm₀ hClear
  refine ⟨hM, hm₀, hmEq, hFrame, ?_⟩
  have hNorm := toricComplexCanonicalCubeCartierFrameChange_normSq C.baseIndex D.baseIndex (P x) hBaseRegion
  change Complex.normSq (((complexChartTransitionMatrix S (P x)).det⁻¹) ^ 3 * ((m (P x))⁻¹) ^ 8) =
    Complex.normSq (toricComplexCanonicalCubeCartierFrameChange C.baseIndex D.baseIndex (P x)) at hNorm
  rw [hFrame]
  exact (map_mul Complex.normSq _ _).trans
    ((congrArg (fun r => Complex.normSq (v (T x)) * r) hNorm).trans
      (map_mul Complex.normSq _ _).symm)

end

end Uniruledness.AbelianCover

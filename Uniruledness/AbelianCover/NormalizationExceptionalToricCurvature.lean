import Uniruledness.AbelianCover.HermitianLineCurvatureChartRestriction
import Uniruledness.AbelianCover.HolomorphicLineSectionFrameChange
import Uniruledness.AbelianCover.NormalizationExceptionalDivisorCorrectionRefinement
import Uniruledness.AbelianCover.NormalizationCanonicalCurvatureAtlasComparison
import Uniruledness.AbelianCover.NormalizationToricDivisorCurvatureClasses
import Uniruledness.AbelianCover.NormalizationToricRayAffineGenerator
import Uniruledness.AbelianCover.ToricComplexRayEquationTransition

/-!
# Comparing the twenty-seven exceptional lines with the toric pullback line
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Filter Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev C := normalizationCanonicalCorrectionChart
private abbrev d (q : M) := (C q).chart
private abbrev b (q : M) := (C q).ambient.baseIndex
private abbrev P (q : M) := normalizationChartVertexProjection (C q).ambient
private abbrev g := normalizationToricDivisorTransition (boundaryDivisor 0)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

private abbrev c (i : R.indices) := (R.analyticChart i).chart
private abbrev k (i : R.indices) : M := i.val
private abbrev gR (i j : R.indices) := g (k R i) (k R j)

variable (hAlign : ∀ i : R.indices, R.analyticChart i =
    (C (k R i)).toAnalyticChart.restrictToAlgebraicOpen (R.algebraicOpen i))

include hAlign in
private theorem source_subset (i : R.indices) : (c R i).source ⊆ (d (k R i)).source := by
  change (R.analyticChart i).chart.source ⊆ _
  rw [hAlign i]
  exact inter_subset_left

include hAlign in
private theorem target_subset (i : R.indices) : (c R i).target ⊆ (d (k R i)).target := by
  change (R.analyticChart i).chart.target ⊆ _
  rw [hAlign i]
  exact inter_subset_left

include hAlign in
private theorem chart_eq (i : R.indices) : (c R i : M → V) = (d (k R i) : M → V) := by
  change ((R.analyticChart i).chart : M → V) = _
  rw [hAlign i]
  rfl

include hAlign in
private theorem chart_symm_eq (i : R.indices) : ((c R i).symm : V → M) = ((d (k R i)).symm : V → M) := by
  change ((R.analyticChart i).chart.symm : V → M) = _
  rw [hAlign i]
  rfl

private theorem chart_transition_analyticAt (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

include hAlign in
private theorem gR_analyticAt_ne_zero (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) :
    AnalyticAt ℂ (gR R i j) x ∧ gR R i j x ≠ 0 :=
  normalizationToricDivisorTransition_analyticAt_ne_zero _ _ _ x
    (chartRestriction_overlap_subset (k R) (R.source_subset hAlign) (R.target_subset hAlign)
      (R.chart_symm_eq hAlign) i j hx)

private def rayEquationValue (i : R.indices) (v : V) : ℂ :=
  toricComplexChartEvaluation (b (k R i)) (P (k R i) v) (rayEquation ℂ Finset.Subset.rfl 0)

include hAlign in
private theorem rayEquationValue_analyticAt (i : R.indices) (v : V) (hv : v ∈ (c R i).target) :
    AnalyticAt ℂ (R.rayEquationValue i) v := by
  let D := C (k R i)
  have hA := normalizationChartVertexProjection_analyticAt D.ambient v
    (D.domain_subset (D.target_subset_domain (R.target_subset hAlign i hv)))
  change AnalyticAt ℂ (fun y => MvPolynomial.aeval (P (k R i) y)
    (maximalChartRingEquiv ℂ (b (k R i)) (rayEquation ℂ Finset.Subset.rfl 0))) v
  exact (complexPolynomial_analyticAt _ _).comp hA

private def raySection : ChartHolomorphicLineSection (c R) (gR R) where
  coefficient := R.rayEquationValue
  analyticAt := R.rayEquationValue_analyticAt hAlign
  transition i j q hi hj := by
    have hI := correctionChartVertexProjection_eq (k R i) q (R.source_subset hAlign i hi)
    have hJ := correctionChartVertexProjection_eq (k R j) q (R.source_subset hAlign j hj)
    unfold rayEquationValue
    rw [R.chart_eq hAlign i, R.chart_eq hAlign j]
    exact toricComplexRayEquation_frameChange 0 _ _ _ _ (hI.trans hJ.symm)

private def rayMetric : ChartHermitianLineMetric (c R) (gR R) :=
  (normalizationToricDivisorReferenceMetric (boundaryDivisor 0)).restrictCharts
    (k R) (R.source_subset hAlign) (R.target_subset hAlign) (R.chart_eq hAlign)

/-- The toric curvature class written in the finite exceptional atlas. -/
def refinedToricRayCurvatureClass : AtlasDeRhamTwo (c R) (holomorphicAtlasDerivative (c R)) :=
  Submodule.Quotient.mk (chartHermitianLineMetricCurvature (c R) (holomorphicAtlasDerivative (c R))
    (gR R) R.chart_transition_analyticAt
    (fun i j x hx => (R.chart_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (R.gR_analyticAt_ne_zero hAlign i j x hx).1)
    (fun i j x hx => (R.gR_analyticAt_ne_zero hAlign i j x hx).2)
    (R.rayMetric hAlign))

variable (hCenter : ∀ i : R.indices, k R i ∈ (c R i).source)
  (hRef : ∀ i : R.indices, R.algebraicOpen i ≤ p ⁻¹ᵁ toricCechChartOpen ℂ (b (k R i)))

private def rayGenerator (i : R.indices) : Γ(Z, R.algebraicOpen i) :=
  (normalizationAffineOpen_toricRayGenerator (b (k R i)) 0 (R.isAffineOpen i) (hRef i)).choose

private theorem rayGenerator_span (i : R.indices) :
    ((rayBoundaryIdeal ℂ 0).comap p).ideal ⟨R.algebraicOpen i, R.isAffineOpen i⟩ =
      Ideal.span {R.rayGenerator hRef i} :=
  (normalizationAffineOpen_toricRayGenerator (b (k R i)) 0 (R.isAffineOpen i) (hRef i)).choose_spec.1

private def rayFrameUnit (i : R.indices) : Γ(Z, R.algebraicOpen i)ˣ :=
  (R.productEquation_associated i (k R i) (hCenter i)
    (R.rayGenerator hRef i) (R.rayGenerator_span hRef i)).choose

private theorem rayFrameUnit_eq (i : R.indices) :
    R.productEquation i * (R.rayFrameUnit hCenter hRef i : Γ(Z, R.algebraicOpen i)) =
      R.rayGenerator hRef i :=
  (R.productEquation_associated i (k R i) (hCenter i)
    (R.rayGenerator hRef i) (R.rayGenerator_span hRef i)).choose_spec

private def frameFactor (i : R.indices) (v : V) : ℂ :=
  normalizationAffineSectionValue (R.isAffineOpen i) (R.rayFrameUnit hCenter hRef i : Γ(Z, R.algebraicOpen i))
    ((c R i).symm v)

private theorem frameFactor_analyticAt_ne_zero (i : R.indices) (v : V) (hv : v ∈ (c R i).target) :
    AnalyticAt ℂ (R.frameFactor hCenter hRef i) v ∧ R.frameFactor hCenter hRef i v ≠ 0 := by
  have hQ := R.subordinate i _ ((c R i).map_target hv)
  refine ⟨normalizationAffineSectionValue_analyticAt (R.isAffineOpen i) _ (R.analyticChart i) v hv hQ, ?_⟩
  unfold frameFactor normalizationAffineSectionValue
  rw [dite_eq_left hQ]
  exact ((R.rayFrameUnit hCenter hRef i).isUnit.map _).ne_zero

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem raySection_eq_frameFactor_mul (i : R.indices) (q : M) (hq : q ∈ (c R i).source) :
    (R.raySection hAlign).coefficient i (c R i q) =
      R.frameFactor hCenter hRef i (c R i q) * R.boundaryPreimageSection.coefficient i (c R i q) := by
  have hQ := R.subordinate i q hq
  have hProj := (correctionChartVertexProjection_eq (k R i) q (R.source_subset hAlign i hq)).symm
  have hVal := (normalizationAffineOpen_toricRayGenerator (b (k R i)) 0 (R.isAffineOpen i) (hRef i)).choose_spec.2
    q hQ (P (k R i) (d (k R i) q)) hProj
  rw [R.boundaryPreimageSection_coefficient i q hq]
  unfold frameFactor
  rw [(c R i).left_inv hq]
  change R.rayEquationValue i (c R i q) = _
  unfold rayEquationValue normalizationAffineSectionValue
  rw [R.chart_eq hAlign i, dite_eq_left hQ, dite_eq_left hQ, mul_comm, ← map_mul, R.rayFrameUnit_eq hCenter hRef]
  exact hVal.symm

include hCenter hRef in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The toric pullback ray class equals the sum of the exceptional
divisor classes on their common finite analytic refinement. -/
theorem refinedToricRayCurvatureClass_eq_sum :
    R.refinedToricRayCurvatureClass hAlign = ∑ a : ULift CoverCharacter, R.curvatureClass a := by
  have hFrame := (R.raySection hAlign).frameChange_of_unit_multiple R.boundaryPreimageSection
    (R.frameFactor hCenter hRef)
    (fun i j x hx => (R.gR_analyticAt_ne_zero hAlign i j x hx).1.continuousAt)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1.continuousAt)
    (fun i x hx => (R.frameFactor_analyticAt_ne_zero hCenter hRef i x hx).1.continuousAt)
    (R.raySection_eq_frameFactor_mul hAlign hCenter hRef)
    normalizationComplexPoint_dense_rayZeroComplement
    (fun i q hq hD => by
      rw [R.boundaryPreimageSection_coefficient i q hq, ne_eq, R.productEquation_vanishes_iff i q hq]
      rw [Scheme.IdealSheafData.support_comap]
      change p (normalizationComplexPointSupport q) ∉ ((rayBoundaryIdeal ℂ 0).support : Set (toricScheme ℂ))
      rwa [rayBoundaryIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal])
  rw [← R.boundaryPreimageCurvatureClass_eq_sum]
  symm
  exact chartHermitianLineMetric_curvatureClass_eq_of_changeFrame
    (holomorphicAtlasDerivative (c R)) R.chart_transition_analyticAt
    (fun i j x hx => (R.chart_transition_analyticAt i j x hx).differentiableAt.hasFDerivAt)
    (fun i j x hx => (R.gR_analyticAt_ne_zero hAlign i j x hx).1)
    (fun i j x hx => (R.gR_analyticAt_ne_zero hAlign i j x hx).2)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).1)
    (fun i j x hx => (R.boundaryPreimageTransition_analyticAt_ne_zero i j x hx).2)
    (fun i x hx => (R.frameFactor_analyticAt_ne_zero hCenter hRef i x hx).1)
    (fun i x hx => (R.frameFactor_analyticAt_ne_zero hCenter hRef i x hx).2)
    hFrame (R.rayMetric hAlign) R.boundaryPreimageMetric

private abbrev ordinary (q : M) := (normalizationComplexPoint_has_analyticChart q).choose

private theorem ordinary_cover (q : M) : q ∈ (ordinary q).chart.source :=
  (normalizationComplexPoint_has_analyticChart q).choose_spec

private theorem correction_cover (q : M) : q ∈ (d q).source := by
  letI := normalizationCanonicalCorrectionChartedSpace
  exact mem_chart_source V q

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The restricted toric ray metric represents the ordinary toric
curvature class after changing to the finite analytic atlas. -/
theorem refinedToricRayCurvatureClass_eq_changeAtlas :
    R.refinedToricRayCurvatureClass hAlign =
      normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover
        (normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 0)) := by
  let o (q : M) := (ordinary q).chart
  have hOO (i j : M) (x : V) (hx : x ∈ ((o i).symm.trans (o j)).source) :
      AnalyticAt ℂ ((o i).symm.trans (o j)) x := (ordinary i).transition_analyticAt (ordinary j) x hx.1 hx.2
  have hCO (i : R.indices) (j : M) (x : V) (hx : x ∈ ((c R i).symm.trans (o j)).source) :
      AnalyticAt ℂ ((c R i).symm.trans (o j)) x :=
    (R.analyticChart i).transition_analyticAt (ordinary j) x hx.1 hx.2
  have hOD (i j : M) (x : V) (hx : x ∈ ((o i).symm.trans (d j)).source) :
      AnalyticAt ℂ ((o i).symm.trans (d j)) x :=
    (ordinary i).transition_analyticAt (C j).toAnalyticChart x hx.1 hx.2
  have hCD (i : R.indices) (j : M) (x : V) (hx : x ∈ ((c R i).symm.trans (d j)).source) :
      AnalyticAt ℂ ((c R i).symm.trans (d j)) x :=
    (R.analyticChart i).transition_analyticAt (C j).toAnalyticChart x hx.1 hx.2
  let hDD := normalizationCanonicalCorrectionCharts_transition_analyticAt
  let β := normalizationToricDivisorCurvatureClass (boundaryDivisor 0)
  change R.refinedToricRayCurvatureClass hAlign =
    atlasDeRhamTwo_change R.chart_transition_analyticAt hOO hCO ordinary_cover
      (atlasDeRhamTwo_change hOO hDD hOD correction_cover β)
  rw [atlasDeRhamTwo_change_comp R.chart_transition_analyticAt hOO hCO ordinary_cover
    hDD hCD hOD correction_cover]
  symm
  exact chartHermitianLineMetric_curvatureClass_restrictCharts (k R)
    (R.source_subset hAlign) (R.target_subset hAlign) (R.chart_eq hAlign) (R.chart_symm_eq hAlign)
    R.chart_transition_analyticAt hDD hCD correction_cover
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero _ i j x hx).1)
    (fun i j x hx => (normalizationToricDivisorTransition_analyticAt_ne_zero _ i j x hx).2)
    (normalizationToricDivisorReferenceMetric (boundaryDivisor 0))

end NormalizationExceptionalDivisorAtlas

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual twenty-seven exceptional divisors have ordinary real
curvature classes whose sum is the toric pullback of the ray-zero class. -/
theorem normalizationExceptionalDivisor_curvatureClassOrdinary_sum :
    ∃ R : NormalizationExceptionalDivisorAtlas,
      (∑ a : ULift CoverCharacter, R.curvatureClassOrdinary a) =
        normalizationToricDivisorCurvatureClassOrdinary (boundaryDivisor 0) := by
  obtain ⟨R, h⟩ := normalizationExceptionalDivisorAtlas_exists_correctionRefinement
  let E := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover
  refine ⟨R, E.injective ?_⟩
  change E.toLinearMap (∑ a : ULift CoverCharacter, R.curvatureClassOrdinary a) = E _
  rw [_root_.map_sum E.toLinearMap]
  change (∑ a : ULift CoverCharacter, E (E.symm (R.curvatureClass a))) = E _
  simp only [LinearEquiv.apply_symm_apply]
  exact ((R.refinedToricRayCurvatureClass_eq_changeAtlas (fun i => (h i).2.2)).symm.trans
    (R.refinedToricRayCurvatureClass_eq_sum (fun i => (h i).2.2) (fun i => (h i).1) (fun i => (h i).2.1))).symm

end

end Uniruledness.AbelianCover

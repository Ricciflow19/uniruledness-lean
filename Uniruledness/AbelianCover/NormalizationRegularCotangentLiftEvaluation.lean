import Uniruledness.AbelianCover.NormalizationAffineCotangentChartRules
import Uniruledness.AbelianCover.NormalizationAnalyticVertexProjection
import Uniruledness.AbelianCover.NormalizationCechBaseCoefficientEvaluation
import Uniruledness.AbelianCover.NormalizationCechCharacterFrameEvaluation
import Uniruledness.AbelianCover.NormalizationCechRegularCotangentLift
import Uniruledness.AbelianCover.ToricAlgebraicCotangentComplexEvaluation

/-!
# Analytification of the character-weighted regular toric cotangent lift
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter KaehlerDifferential Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance liftEvaluationIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance liftEvaluationCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev U (J : Finset MaximalChart) := n ⁻¹ᵁ J.inf (toricCechChartOpen ℂ)
private abbrev hAff (J : Finset MaximalChart) (hJ : J.Nonempty) :=
  (toricCechIntersection_isAffine ℂ J hJ).preimage n

private theorem raysSubset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun _ hj => mem_cechCommonRays.mp hj i hi

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any analytic chart, the analytified algebraic character lift
is the pullback of the evaluated base covector times its character frame. -/
theorem normalizationCechRegularCotangentLift_evaluation (J : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ J) (A : NormalizationComplexAnalyticChart)
    (x : V) (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (normalizationComplexOpen (U J)))
    (z : V) (hz : normalizationComplexProjection (A.chart.symm x) = toricComplexVertexMap i z)
    (a : CoverCharacter) (ω : ToricCotangentCechSection ℂ J) :
    let q := A.chart.symm x
    let E := normalizationCechBaseCoefficientEvaluation J i hi q hx.2
    let P := normalizationProjectionInVertex i ∘ A.chart.symm
    normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen (U J)) x hx
      (normalizationAffineCotangentSection (hAff J ⟨i, hi⟩)
        (normalizationCechRegularCotangentLift J i hi a ω)) =
      normalizationVertexCharacterFrameValue i z q hz a •
        (toricFaceComplexCovector (raysSubset hi) E ω).comp (fderiv ℂ P x) := by
  let q := A.chart.symm x
  let E := normalizationCechBaseCoefficientEvaluation J i hi q hx.2
  let hU := hAff J ⟨i, hi⟩
  let P := normalizationProjectionInVertex i ∘ A.chart.symm
  let b := toricFaceCotangentBasis ℂ (raysSubset hi)
  let F := normalizationCechBaseCoefficient J i hi
  letI : Algebra ℂ Γ(X, U J) :=
    (schemeSectionsGroundHom ℂ (n ≫ toricStructureMap ℂ) (U J)).hom.toAlgebra
  let evaluation := normalizationAnalyticCotangentChartEvaluation A _ x hx
  have hR : normalizationComplexProjection q ∈ (toricComplexVertexChart i).source := by
    rw [toricComplexVertexChart_source, hz]
    exact mem_range_self _
  have hProj := normalizationProjectionInVertex_chart_analyticAt A i x hx.1 hR
  let r (t : Fin 3) := restrictChartRing ℂ (raysSubset hi) (chartCoordinateMonomial ℂ i t)
  let β (t : Fin 3) : Ω := ContinuousLinearMap.proj t
  have hD (t : Fin 3) :
      evaluation (normalizationAffineCotangentSection hU (cotangentOfAlgHom F (b t))) =
        (β t).comp (fderiv ℂ P x) := by
    have hNearU : ∀ᶠ y in 𝓝 x, normalizationComplexPointSupport (A.chart.symm y) ∈ U J :=
      (A.chart.symm.continuousAt hx.1).eventually
        ((normalizationComplexPointSupport_isOpen_preimage (U J)).eventually_mem hx.2)
    have hNearR : ∀ᶠ y in 𝓝 x, normalizationComplexProjection (A.chart.symm y) ∈
        (toricComplexVertexChart i).source :=
      (normalizationComplexProjection_continuous.continuousAt.comp (A.chart.symm.continuousAt hx.1)).eventually
        ((toricComplexVertexChart i).open_source.eventually_mem hR)
    have hNear : normalizationAffineSectionValue hU (F (r t)) ∘ A.chart.symm =ᶠ[𝓝 x]
        (β t) ∘ P := by
      filter_upwards [hNearU, hNearR] with y hy hyR
      have h := ((toricComplexVertexChart i).left_inv hyR).symm
      have hY : normalizationComplexProjection (A.chart.symm y) = toricComplexVertexMap i (P y) := h
      change normalizationAffineSectionValue hU (F (r t)) (A.chart.symm y) = P y t
      rw [normalizationAffineSectionValue, dite_eq_left hy]
      exact normalizationCechBaseCoefficientEvaluation_coordinate J i hi (A.chart.symm y) hy (P y) hY t
    change evaluation (normalizationAffineCotangentSection hU
      (cotangentOfAlgHom F (toricFaceCotangentBasis ℂ (raysSubset hi) t))) = _
    rw [toricFaceCotangentBasis_apply, cotangentOfAlgHom_D]
    change evaluation (normalizationAffineCotangentSection hU (D ℂ Γ(X, U J) (F (r t)))) = _
    change normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen (U J)) x hx
      (normalizationAffineCotangentSection hU (D ℂ Γ(X, U J) (F (r t)))) = _
    rw [normalizationAffineCotangentChartEvaluation_D, hNear.fderiv_eq]
    exact (((β t).hasFDerivAt).comp x hProj.differentiableAt.hasFDerivAt).fderiv
  have hLinear : evaluation (normalizationAffineCotangentSection hU (cotangentOfAlgHom F ω)) =
      (toricFaceComplexCovector (raysSubset hi) E ω).comp (fderiv ℂ P x) := by
    conv_lhs => rw [← b.sum_repr ω]
    simp only [map_sum, cotangentOfAlgHom_smul]
    unfold toricFaceComplexCovector
    have hSum : (∑ t, E (b.repr ω t) • β t).comp (fderiv ℂ P x) =
        ∑ t, (E (b.repr ω t) • β t).comp (fderiv ℂ P x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, sum_apply]
    change _ = (∑ t, E (b.repr ω t) • β t).comp (fderiv ℂ P x)
    rw [hSum]
    apply Finset.sum_congr rfl
    intro t _
    change normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen (U J)) x hx
        (normalizationAffineCotangentSection hU (F (b.repr ω t) • cotangentOfAlgHom F (b t))) = _
    rw [normalizationAffineCotangentChartEvaluation_smul, ContinuousLinearMap.smul_comp]
    exact congrArg (fun p : Ω => E (b.repr ω t) • p) (hD t)
  change normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen (U J)) x hx
      (normalizationAffineCotangentSection hU
        (normalizationCechCharacterFrame J i hi a • cotangentOfAlgHom F ω)) = _
  rw [normalizationAffineCotangentChartEvaluation_smul, normalizationCechCharacterFrame_evaluation J i hi z q hz hx.2]
  exact congrArg (fun p : Ω => normalizationVertexCharacterFrameValue i z q hz a • p) hLinear

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.NormalizationAnalyticCotangentRegularDifferential
import Uniruledness.AbelianCover.NormalizationCotangentChartEvaluation

/-!
# Multiplication and differentiation for actual affine analytification
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter KaehlerDifferential Opposite Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance affineCotangentRulesIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance affineCotangentRulesCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev g := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev c (i : Z) := (normalizationComplexPoint_has_analyticChart i).choose.chart

variable {U : X.Opens}

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationAffineCotangentChartEvaluation_smul (hU : IsAffineOpen U)
    (A : NormalizationComplexAnalyticChart) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (normalizationComplexOpen U))
    (r : Γ(X, U)) :
    letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ g U).hom.toAlgebra
    ∀ ω : Ω[Γ(X, U)⁄ℂ],
      normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen U) x hx
        (normalizationAffineCotangentSection hU (r • ω)) =
      normalizationAffineOpenEvaluation hU (A.chart.symm x) hx.2 r •
        normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen U) x hx
          (normalizationAffineCotangentSection hU ω) := by
  letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ g U).hom.toAlgebra
  intro ω
  let q := A.chart.symm x
  let T := A.chart.symm.trans (c q)
  have hq : q ∈ (c q).source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hInv : (c q).symm (T x) = q := (c q).left_inv hq
  have hy : T x ∈ cotangentChartDomain c (normalizationComplexOpen U) q := by
    refine ⟨(c q).map_source hq, ?_⟩
    change (c q).symm (T x) ∈ normalizationComplexOpen U
    rw [hInv]
    exact hx.2
  let E := normalizationAffineCotangentFiberMap hU q (T x) hy
  letI : Module Γ(X, U) (V →L[ℂ] ℂ) := Module.compHom _
    (normalizationAffineOpenEvaluation hU ((c q).symm (T x)) hy.2)
  change (E (r • ω)).comp (fderiv ℂ T x) =
    normalizationAffineOpenEvaluation hU q hx.2 r • (E ω).comp (fderiv ℂ T x)
  have hE := E.map_smul r ω
  change E (r • ω) = normalizationAffineOpenEvaluation hU ((c q).symm (T x)) hy.2 r • E ω at hE
  have eCongr (w w' : Z) (hw : normalizationComplexPointSupport w ∈ U)
      (hw' : normalizationComplexPointSupport w' ∈ U) (hh : w = w') :
      normalizationAffineOpenEvaluation hU w hw r = normalizationAffineOpenEvaluation hU w' hw' r := by
    subst w'
    rfl
  rw [hE, eCongr _ _ hy.2 hx.2 hInv, ContinuousLinearMap.smul_comp]

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationAffineCotangentChartEvaluation_D (hU : IsAffineOpen U)
    (A : NormalizationComplexAnalyticChart) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (normalizationComplexOpen U))
    (r : Γ(X, U)) :
    letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ g U).hom.toAlgebra
    normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen U) x hx
      (normalizationAffineCotangentSection hU (D ℂ Γ(X, U) r)) =
      fderiv ℂ (normalizationAffineSectionValue hU r ∘ A.chart.symm) x := by
  letI : Algebra ℂ Γ(X, U) := (schemeSectionsGroundHom ℂ g U).hom.toAlgebra
  rw [normalizationAffineCotangentSection_D]
  let q := A.chart.symm x
  let T := A.chart.symm.trans (c q)
  let F := normalizationAffineSectionValue hU r
  have hq : q ∈ (c q).source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hInv : (c q).symm (T x) = q := (c q).left_inv hq
  have hTarget : T x ∈ (c q).target := (c q).map_source hq
  have hT : AnalyticAt ℂ T x :=
    A.transition_analyticAt (normalizationComplexPoint_has_analyticChart q).choose x hx.1 hq
  have hF := normalizationAffineSectionValue_analyticAt hU r
    (normalizationComplexPoint_has_analyticChart q).choose (T x) hTarget (hInv.symm ▸ hx.2)
  change AnalyticAt ℂ (F ∘ (c q).symm) (T x) at hF
  have hNear : F ∘ A.chart.symm =ᶠ[𝓝 x] (F ∘ (c q).symm) ∘ T := by
    filter_upwards [T.open_source.eventually_mem ⟨hx.1, hq⟩] with y hy
    exact congrArg F ((c q).left_inv hy.2).symm
  change (fderiv ℂ (F ∘ (c q).symm) (T x)).comp (fderiv ℂ T x) = _
  rw [hNear.fderiv_eq, fderiv_comp x hF.differentiableAt hT.differentiableAt]

end

end Uniruledness.AbelianCover

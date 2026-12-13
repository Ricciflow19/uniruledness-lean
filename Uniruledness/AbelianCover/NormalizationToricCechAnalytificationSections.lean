import Uniruledness.AbelianCover.CotangentCechPreimageComparison
import Uniruledness.AbelianCover.CotangentCechMaps
import Uniruledness.AbelianCover.NormalizationCharacterCechRationalMap
import Uniruledness.AbelianCover.NormalizationCotangentChartEvaluation
import Uniruledness.AbelianCover.ToricAnalyticCechCover

/-!
# Analytification on individual intersections of the toric base covers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Set TopologicalSpace Uniruledness.AppendixA

noncomputable section

local instance toricCechAnalyticSectionIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance toricCechAnalyticSectionCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev S := TopCat.ofHom ⟨normalizationComplexPointSupport, normalizationComplexPointSupport_continuous⟩
private abbrev f := normalizationComplexProjectionTopCat
private abbrev V := Fin 3 → ℂ
private abbrev F := normalizationAnalyticCotangentSheaf.obj
private abbrev Q := normalizationAnalyticCotangentDirectImage.obj
private abbrev P := normalizationCotangentPresheafOnBase ℂ
private abbrev U := toricCechChartOpen ℂ
private abbrev W := toricAnalyticVertexOpen

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationToricCechAnalyticIntersection_eq (J : Finset MaximalChart) :
    normalizationComplexOpen (p ⁻¹ᵁ J.inf U) = f.frameHom (J.inf W) := by
  rw [schemePreimage_cechInf]
  change S.frameHom (J.inf (fun i => p ⁻¹ᵁ U i)) = f.frameHom (J.inf W)
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    simp only [Finset.inf_insert, map_inf, ih]
    exact congrArg (fun V : Opens Z => V ⊓ f.frameHom (J.inf W))
      (normalizationToricAnalyticOpen_eq_vertexPreimage i)

/-- Evaluate a regular differential as a section on the corresponding
analytic intersection of the same toric base charts. -/
def normalizationToricCechAnalytificationSection (J : Finset MaximalChart) (hJ : J.Nonempty) :
    ModulePresheafCechSection P U J →ₗ[ℂ] ModulePresheafCechSection Q W J :=
  (modulePresheafSectionCongr F (normalizationToricCechAnalyticIntersection_eq J)).toLinearMap.comp
    (normalizationAffineCotangentSection ((toricCechIntersection_isAffine ℂ J hJ).preimage p))

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationToricCechAnalytificationSection_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (hJ : J.Nonempty) (hT : T.Nonempty) (ω : ModulePresheafCechSection P U J) :
    modulePresheafCechRes Q W h (normalizationToricCechAnalytificationSection J hJ ω) =
      normalizationToricCechAnalytificationSection T hT (modulePresheafCechRes P U h ω) := by
  let j := (toricCechIntersection_isAffine ℂ J hJ).preimage p
  let t := (toricCechIntersection_isAffine ℂ T hT).preimage p
  let hAlg := p.preimage_mono (cechOpen_le ℂ h)
  let h₁ := normalizationComplexOpen_mono hAlg
  let hW : T.inf W ≤ J.inf W := Finset.le_inf fun i hi => Finset.inf_le (h hi)
  let h₂ := (OrderHom.ofClass f.frameHom).monotone hW
  let eJ := normalizationToricCechAnalyticIntersection_eq J
  let eT := normalizationToricCechAnalyticIntersection_eq T
  change (F.map (homOfLE h₂).op)
      (modulePresheafSectionCongr F eJ (normalizationAffineCotangentSection j ω)) =
    modulePresheafSectionCongr F eT
      (normalizationAffineCotangentSection t (modulePresheafCechRes P U h ω))
  have he := modulePresheafSectionCongr_restrict F eJ eT h₁ h₂
    (normalizationAffineCotangentSection j ω)
  refine he.symm.trans (congrArg (modulePresheafSectionCongr F eT) ?_)
  exact normalizationAffineCotangentSection_restrict j t hAlg ω

/-- The cochain map from actual algebraic to analytic cotangent sections
on the respective toric vertex covers. -/
def normalizationToricCechAnalytificationOnBase :
    modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q W :=
  modulePresheafCechMapBetweenCovers U W normalizationToricCechAnalytificationSection
    (fun h hJ hT ω => normalizationToricCechAnalytificationSection_restrict h hJ hT ω)

set_option backward.isDefEq.respectTransparency false in
theorem normalizationToricCechAnalytificationSection_evaluate (J : Finset MaximalChart) (hJ : J.Nonempty)
    (A : NormalizationComplexAnalyticChart) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom (J.inf W)))
    (ω : ModulePresheafCechSection P U J) :
    normalizationAnalyticCotangentChartEvaluation A (f.frameHom (J.inf W)) x hx
      (normalizationToricCechAnalytificationSection J hJ ω) =
    normalizationAnalyticCotangentChartEvaluation A (normalizationComplexOpen (p ⁻¹ᵁ J.inf U)) x
      ((normalizationToricCechAnalyticIntersection_eq J).symm ▸ hx)
      (normalizationAffineCotangentSection ((toricCechIntersection_isAffine ℂ J hJ).preimage p) ω) := by
  let U' := normalizationComplexOpen (p ⁻¹ᵁ J.inf U)
  let e := normalizationToricCechAnalyticIntersection_eq J
  let ω' := normalizationAffineCotangentSection ((toricCechIntersection_isAffine ℂ J hJ).preimage p) ω
  change normalizationAnalyticCotangentChartEvaluation A _ x hx (modulePresheafSectionCongr F e ω') = _
  have h (Y : Opens Z) (hY : U' = Y) (hy : x ∈ holomorphicCotangentExtraChartDomain A.chart Y) :
      normalizationAnalyticCotangentChartEvaluation A Y x hy (modulePresheafSectionCongr F hY ω') =
      normalizationAnalyticCotangentChartEvaluation A U' x (hY.symm ▸ hy) ω' := by
    subst Y
    rfl
  exact h _ e hx

end

end Uniruledness.AbelianCover

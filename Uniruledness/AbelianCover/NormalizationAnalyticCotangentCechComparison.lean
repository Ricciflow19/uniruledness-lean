import Uniruledness.AbelianCover.CotangentCechHOneMap
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentRegularDifferential
import Uniruledness.AbelianCover.NormalizationCotangentCechLogComparison

/-!
# Analytification on the affine cotangent Čech complex
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

local instance analyticCechBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance analyticCechBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev f := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev g := f ≫ toricStructureMap ℂ

local instance analyticCechCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace
private abbrev c (i : Z) := chartAt V i

/-- Holomorphic cotangent sections on the complex points of each algebraic open. -/
def normalizationAnalyticCotangentOnZariskiOpens : X.Opensᵒᵖ ⥤ ModuleCat ℂ :=
  normalizationComplexOpen_mono.functor.op ⋙ holomorphicCotangentPresheaf c

private abbrev P := schemeCotangentPresheaf ℂ g
private abbrev Q := normalizationAnalyticCotangentOnZariskiOpens

variable {I : Type} [DecidableEq I]

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The algebraic and complex cotangent cochains are related by the
linear maps sending regular differentials to ordinary holomorphic forms. -/
def normalizationCotangentCechAnalytification (U : I → X.Opens)
    (hAffine : ∀ i, IsAffineOpen (U i)) :
    modulePresheafCechComplex P U ⟶ modulePresheafCechComplex Q U := by
  letI : IsFinite f := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
  letI : IsSeparated (toricStructureMap ℂ) := toricStructureMap_separated ℂ
  letI : IsSeparated g := inferInstance
  let hAff (J : Finset I) (hJ : J.Nonempty) : IsAffineOpen (J.inf U) :=
    isAffineOpen_finsetInf_of_separated g U hAffine J hJ
  refine modulePresheafCechMapOnCover U (fun J hJ => normalizationAffineCotangentSection (hAff J hJ)) ?_
  intro J L hJL hJ hL ω
  let h : L.inf U ≤ J.inf U := Finset.le_inf fun i hi => Finset.inf_le (hJL hi)
  exact normalizationAffineCotangentSection_restrict (hAff J hJ) (hAff L hL) h ω

/-- Analytification gives a linear map on the first Čech cohomology
of an affine cover of the explicit normalization. -/
def normalizationCotangentCechHOneAnalytification (U : I → X.Opens)
    (hAffine : ∀ i, IsAffineOpen (U i)) :
    ModulePresheafCechHOne P U →ₗ[ℂ] ModulePresheafCechHOne Q U :=
  modulePresheafCechHOneMap (normalizationCotangentCechAnalytification U hAffine)

private abbrev toricPreimageOpen (i : MaximalChart) := f ⁻¹ᵁ toricCechChartOpen ℂ i

private theorem toricPreimageOpen_affine (i : MaximalChart) : IsAffineOpen (toricPreimageOpen i) := by
  letI : IsFinite f := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
  letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
  letI : IsAffine (faceScheme ℂ (chartFacets i)) := inferInstanceAs (IsAffine (Spec _))
  exact (isAffineOpen_opensRange (maximalChartInclusion ℂ i)).preimage f

/-- The analytic comparison map for the eight opens used in the
dimension computation of algebraic cotangent cohomology. -/
def normalizationToricPreimageCechAnalytification :
    NormalizationPreimageCotangentCechHOne ℂ →ₗ[ℂ] ModulePresheafCechHOne Q toricPreimageOpen :=
  normalizationCotangentCechHOneAnalytification toricPreimageOpen toricPreimageOpen_affine

end

end Uniruledness.AbelianCover

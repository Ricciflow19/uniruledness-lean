import Uniruledness.AbelianCover.ComplexificationKernelComparison
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentDerivedComparison
import Uniruledness.AbelianCover.NormalizationOneOneAnalyticKernel
import Uniruledness.AbelianCover.NormalizationOneOneComplexification

/-!
# Dimension of the real (1,1) space from surjectivity of analytification
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Complex Matrix TensorProduct Uniruledness.AppendixA
open scoped ComplexOrder TensorProduct

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev g := p ≫ toricStructureMap ℂ
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of Z)

local instance oneOneFromAnalytificationIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance oneOneFromAnalytificationCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ
local instance oneOneFromAnalytificationSchemeHasExt (X : Scheme.{0}) : HasExt.{0} X.Modules :=
  hasExt_of_enoughInjectives X.Modules
local instance oneOneFromAnalytificationTopHasExt : HasExt.{0} Sheaves := hasExt_of_enoughInjectives _
local instance oneOneFromAnalytificationCharted : ChartedSpace V Z := normalizationComplexAnalyticChartedSpace

private abbrev c (i : Z) := chartAt V i
private abbrev A := holomorphicAtlasDerivative c
private abbrev OneOne := realOneOneChartClasses c A
private abbrev OneOneForms := realOneOneChartForms c A

local instance oneOneFromAnalytificationClosedAddCommGroup :
    AddCommGroup ↥(closedChartTwoForms c A) := Submodule.addCommGroup _
local instance oneOneFromAnalytificationFormsAddCommGroup :
    AddCommGroup ↥OneOneForms := Submodule.addCommGroup _

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
private def classMap : ↥OneOneForms →ₗ[ℝ] ↥OneOne where
  toFun u := ⟨Submodule.Quotient.mk u.val, ⟨u.val, u.property, rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem classMap_surjective : Function.Surjective classMap := by
  intro a
  obtain ⟨u, hu, h⟩ := a.property
  exact ⟨⟨u, hu⟩, Subtype.ext h⟩

set_option backward.isDefEq.respectTransparency false in
private abbrev complexifiedComparison := complexComparisonExtension (W := ↥OneOneForms)
  (H := chartAnalyticCotangentHOne c) normalizationOneOneAnalyticLinearMap

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the normalization the image of the complexified curvature
comparison surjects onto the complexified real de Rham (1,1) space. -/
theorem normalizationOneOne_exists_complexification_surjection
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (background : closedChartTwoForms c A)
    (hH : ∀ i x, x ∈ (c i).target → (H i x).PosDef)
    (hAssoc : ∀ i x, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a b : ℂ,
      background.val i x ![Pi.single j a, Pi.single l b] = (star a * H i x j l * b).im) :
    ∃ q : complexifiedComparison.range →ₗ[ℂ]
        normalizationComplexifiedOneOne, Function.Surjective q := by
  apply exists_complexification_image_surjection (W := ↥OneOneForms) (Q := ↥OneOne)
    (H := chartAnalyticCotangentHOne c) normalizationOneOneAnalyticLinearMap classMap classMap_surjective
  intro u v h
  obtain ⟨hu, hv⟩ :=
    normalizationOneOneAnalyticKernel_exact_of_kahler H background hH hAssoc u v h
  exact ⟨Subtype.ext ((Submodule.Quotient.mk_eq_zero (exactChartTwoForms c A)).mpr hu),
    Subtype.ext ((Submodule.Quotient.mk_eq_zero (exactChartTwoForms c A)).mpr hv)⟩

set_option maxHeartbeats 9500000 in
set_option synthInstance.maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Surjectivity of the actual algebraic-to-analytic cotangent
cohomology map supplies the dimension bound needed for the Kähler
scalar-curvature obstruction. -/
theorem normalizationOneOne_finrank_eq_of_analytification_surjective
    (H : Z → V → Matrix (Fin 3) (Fin 3) ℂ) (background : closedChartTwoForms c A)
    (hH : ∀ i x, x ∈ (c i).target → (H i x).PosDef)
    (hAssoc : ∀ i x, x ∈ (c i).target → ∀ j l : Fin 3, ∀ a b : ℂ,
      background.val i x ![Pi.single j a, Pi.single l b] = (star a * H i x j l * b).im)
    (hSurj : Function.Surjective normalizationCotangentDerivedHOneAnalytification) :
    Module.finrank ℝ OneOne = 29 := by
  let := schemeModuleGroundLinear ℂ g
  let F := complexifiedComparison
  obtain ⟨q, hq⟩ := normalizationOneOne_exists_complexification_surjection H background hH hAssoc
  obtain ⟨e, he⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hie : Function.Injective e := (show Function.RightInverse e q from LinearMap.ext_iff.mp he).injective
  let anal := normalizationCotangentDerivedHOneAnalytification
  obtain ⟨r, hr⟩ := anal.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hSurj)
  have hir : Function.Injective r := (show Function.RightInverse r anal from LinearMap.ext_iff.mp hr).injective
  let L := r.comp (F.range.subtype.comp e)
  exact normalizationOneOne_finrank_eq_of_comparison L (hir.comp (F.range.subtype_injective.comp hie))

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.CechChangeOpenLattice
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCechComparison
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCohomology
import Uniruledness.AbelianCover.NormalizationCotangentDerivedComparison
import Uniruledness.AbelianCover.TopologicalModuleCechDerivedComparison

/-!
# Analytification on first cotangent sheaf cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA

noncomputable section

local instance derivedAnalytificationBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance derivedAnalytificationBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ
local instance derivedAnalytificationSchemeHasExt (Y : Scheme.{0}) : HasExt.{0} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

private abbrev X := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev Z := normalizationComplexPoints
private abbrev g := p ≫ toricStructureMap ℂ
private abbrev T := TopCat.of Z
private abbrev F := normalizationAnalyticCotangentSheaf

local instance derivedAnalytificationTopHasExt : HasExt.{0} (TopCat.Sheaf (ModuleCat ℂ) T) :=
  hasExt_of_enoughInjectives _

private abbrev S : T ⟶ TopCat.of X :=
  TopCat.ofHom ⟨normalizationComplexPointSupport, normalizationComplexPointSupport_continuous⟩

private abbrev U (i : MaximalChart) := p ⁻¹ᵁ toricCechChartOpen ℂ i
private abbrev W : MaximalChart → Opens Z := S.frameHom ∘ U

private theorem W_cover : iSup W = ⊤ := by
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro z _
    have hz : p z ∈ iSup (toricCechChartOpen ℂ) := by rw [toricCechChartOpen_iSup ℂ]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  change (⨆ i, S.frameHom (U i)) = ⊤
  rw [← map_iSup, hU, map_top]

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Analytification takes first algebraic cotangent sheaf cohomology
to first holomorphic cotangent sheaf cohomology. This map combines
differentiation of regular functions with the finite-cover comparison. -/
def normalizationCotangentDerivedHOneAnalytification :
    letI := schemeModuleGroundLinear ℂ g
    moduleHOne (schemeRelativeCotangentSheaf ℂ g) →ₗ[ℂ] normalizationAnalyticCotangentHOne := by
  letI := schemeModuleGroundLinear ℂ g
  let A := normalizationCotangentDerivedHOneEquiv ℂ
  let B := normalizationToricPreimageCechAnalytification
  let E := modulePresheafCechHOneChangeOpenLattice S.frameHom F.obj U
  let J := topologicalModuleCechHOneToDerived W F W_cover
  exact J.val.comp (E.comp (B.comp A.symm.toLinearMap))

end

end Uniruledness.AbelianCover

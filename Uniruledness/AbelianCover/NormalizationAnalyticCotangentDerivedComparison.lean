import Uniruledness.AbelianCover.CechChangeOpenLattice
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCechComparison
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCohomology
import Uniruledness.AbelianCover.NormalizationCotangentDerivedComparison
import Uniruledness.AbelianCover.TopologicalModuleCechDerivedComparison

/-!
# Analytification on first cotangent sheaf cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
  TopologicalSpace Uniruledness.AppendixA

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
/-- The analytic opens of the normalization lying over the eight
maximal toric charts. -/
abbrev normalizationToricAnalyticOpen (i : MaximalChart) : Opens normalizationComplexPoints :=
  S.frameHom (U i)

private abbrev W := normalizationToricAnalyticOpen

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

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Analytification is surjective if analytic Čech classes have regular
representatives and injective quotient sections lift on the chart opens. -/
theorem normalizationCotangentDerivedHOneAnalytification_surjective_of_cech
    (hCech : Function.Surjective normalizationToricPreimageCechAnalytification)
    (hLift : ∀ i : MaximalChart, Function.Surjective
      ((cokernel.π (Injective.ι F)).hom.app (op (normalizationToricAnalyticOpen i)))) :
    Function.Surjective normalizationCotangentDerivedHOneAnalytification := by
  let := schemeModuleGroundLinear ℂ g
  let A := normalizationCotangentDerivedHOneEquiv ℂ
  have hLift' (i : MaximalChart) : Function.Surjective
      ((cokernel.π (Injective.ι F)).hom.app (op (({i} : Finset MaximalChart).inf W))) := by
    rw [Finset.inf_singleton]
    exact hLift i
  have hJ := topologicalModuleCechHOneToDerived_surjective_of_sections_lift W F W_cover hLift'
  have hE : Function.Surjective (modulePresheafCechHOneChangeOpenLattice S.frameHom F.obj U) := by
    rw [← modulePresheafCechHOneChangeOpenLatticeEquiv_toLinearMap]
    exact (modulePresheafCechHOneChangeOpenLatticeEquiv S.frameHom F.obj U).surjective
  exact hJ.comp (hE.comp (hCech.comp A.symm.surjective))

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.NormalizationCotangentDerivedHOne
import Uniruledness.AbelianCover.NormalizationInvariantCotangentCech

/-!
# Character summands of algebraic derived cotangent cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationDerivedCharacterBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance normalizationDerivedCharacterHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev f := toricStructureMap K
private abbrev p := toricKummerCoverMap K (hBranchRatio K)

/-- The ordinary cotangent complex of the base computes its first
algebraic cotangent sheaf cohomology. -/
def toricBaseCotangentDerivedHOneEquiv :
    letI := schemeModuleGroundLinear K (f K)
    ModulePresheafCechHOne (schemeCotangentPresheaf K (f K)) (toricCechChartOpen K) ≃ₗ[K]
      moduleHOne (schemeRelativeCotangentSheaf K (f K)) :=
  affineCoverCotangentCechDerivedHOneEquiv K (f K) (toricCechChartOpen K)
    (toricCechIntersection_isAffine K) (toricCechChartOpen_iSup K)

theorem toricBaseCotangentDerivedHOne_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    Module.finrank K (moduleHOne (schemeRelativeCotangentSheaf K (f K))) = 3 := by
  letI := schemeModuleGroundLinear K (f K)
  exact (toricBaseCotangentDerivedHOneEquiv K).finrank_eq.symm.trans
    (toricBaseCotangentCechHOne_finrank K hξ)

/-- The character decomposition on the actual Čech complex is
transported to the first algebraic cotangent sheaf cohomology. -/
def normalizationCotangentDerivedHOneCharacterEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (p K ≫ f K)
    moduleHOne (schemeRelativeCotangentSheaf K (p K ≫ f K)) ≃ₗ[K]
      (∀ a : CoverCharacter,
        ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K)) := by
  letI := schemeModuleGroundLinear K (p K ≫ f K)
  exact (normalizationCotangentDerivedHOneEquiv K).symm.trans
    ((normalizationPreimageCotangentCechHOneEquiv K).symm.trans
      (normalizationCotangentCechHOneCharacterDecomposition K hξ))

theorem normalizationCotangentDerivedHOne_character_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) :
    Module.finrank K
      (ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K)) =
      if a = 0 then 3 else 1 :=
  (normalizationCharacterLogCechHOneEquiv K hξ a).finrank_eq.trans (branchCharacterLogCechHOne_finrank K a)

/-- The trivial character factor identifies with first algebraic
cotangent cohomology of the base by the Čech pullback comparison. -/
def normalizationCotangentDerivedHOneTrivialCharacterEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (f K)
    moduleHOne (schemeRelativeCotangentSheaf K (f K)) ≃ₗ[K]
      ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ 0) (toricCechChartOpen K) := by
  letI := schemeModuleGroundLinear K (f K)
  exact (toricBaseCotangentDerivedHOneEquiv K).symm.trans
    (normalizationInvariantCotangentCechPullbackEquiv K hξ)

end

end Uniruledness.AbelianCover

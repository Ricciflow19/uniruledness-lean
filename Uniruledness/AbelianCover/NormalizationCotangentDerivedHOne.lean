import Uniruledness.AbelianCover.NormalizationCotangentDerivedComparison
import Uniruledness.AbelianCover.NormalizationCotangentCechLogComparison

/-!
# Algebraic degree-one cohomology of the normalization's cotangent sheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationDerivedDimensionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationDerivedDimensionHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)
private abbrev p := n K ≫ toricStructureMap K
private abbrev Q := schemeRelativeCotangentSheaf K (p K)

/-- The first algebraic cohomology of the relative cotangent sheaf
of the explicit normalization has dimension 29. -/
theorem normalizationCotangentDerivedHOne_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (p K)
    Module.finrank K (moduleHOne (Q K)) = 29 := by
  letI := schemeModuleGroundLinear K (p K)
  exact (normalizationCotangentDerivedHOneEquiv K).finrank_eq.symm.trans
    (normalizationPreimageCotangentCechHOne_finrank K hξ)

/-- The dimension of the algebraic cotangent sheaf cohomology on the
explicit complex threefold. -/
theorem complexNormalizationCotangentDerivedHOne_finrank :
    letI := hBranchToricFunctionField_charZero ℂ
    letI := schemeModuleGroundLinear ℂ (p ℂ)
    Module.finrank ℂ (moduleHOne (Q ℂ)) = 29 := by
  letI := hBranchToricFunctionField_charZero ℂ
  exact normalizationCotangentDerivedHOne_finrank ℂ (Complex.isPrimitiveRoot_exp 3 (by decide))

end

end Uniruledness.AbelianCover

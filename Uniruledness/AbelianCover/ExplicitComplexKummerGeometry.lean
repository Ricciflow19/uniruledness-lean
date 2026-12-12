import Uniruledness.AbelianCover.ExplicitComplexKummerCover
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth

/-!
# Geometric properties of the explicit complex cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

/-- The four explicit sections give a smooth integral proper complex
scheme, finite and surjective over the toric base, with degree 27. -/
theorem hBranchComplexKummer_geometry :
    letI := hBranchToricFunctionField_charZero ℂ
    let L := KummerField (hBranchRatio ℂ)
    let Z := toricKummerCover ℂ (hBranchRatio ℂ)
    let f := toricKummerCoverMap ℂ (hBranchRatio ℂ)
    IsIntegral Z ∧ IsFinite f ∧ Function.Surjective f ∧
      IsProper (f ≫ toricStructureMap ℂ) ∧ Smooth (f ≫ toricStructureMap ℂ) ∧
      Module.finrank (toricScheme ℂ).functionField L = 27 := by
  let _ := hBranchToricFunctionField_charZero ℂ
  exact ⟨toricKummerCover_isIntegral ℂ _, toricKummerCoverMap_isFinite ℂ _,
    toricKummerCoverMap_surjective ℂ _, toricKummerCover_proper ℂ _,
    hBranchToricKummerCover_smooth ℂ hBranchComplexCubeRoot_primitive,
    hBranchComplexKummer_degree27⟩

/-- The structure morphism of the explicit complex cover has relative dimension three. -/
theorem hBranchComplexKummer_smoothOfRelativeDimension :
    letI := hBranchToricFunctionField_charZero ℂ
    SmoothOfRelativeDimension 3 (toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ) := by
  letI := hBranchToricFunctionField_charZero ℂ
  exact hBranchToricKummerCover_smoothOfRelativeDimension ℂ hBranchComplexCubeRoot_primitive

end Uniruledness.AbelianCover

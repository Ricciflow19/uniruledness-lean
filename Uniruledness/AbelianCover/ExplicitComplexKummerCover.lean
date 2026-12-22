import Mathlib.RingTheory.RootsOfUnity.Complex
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts

/-!
# Specialize the explicit toric Kummer construction to the complex numbers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

local instance (K : Type u) [Field K] : IsIntegral (toricScheme K) := toricScheme_isIntegral K

noncomputable def hBranchGroundFieldMap (K : Type u) [Field K] [CharZero K] :
    K →+* (toricScheme K).functionField :=
  (affineChartFunctionFieldMap (hBranchPolynomialChart K 0)).hom.comp
    (algebraMap K (MvPolynomial (Fin 3) K))

theorem hBranchToricFunctionField_charZero (K : Type u) [Field K] [CharZero K] :
    CharZero (toricScheme K).functionField where
  cast_injective := fun m n h =>
    Nat.cast_injective (R := K) ((hBranchGroundFieldMap K).injective (by
      simpa only [map_natCast] using h))

noncomputable def hBranchComplexCubeRoot : (toricScheme ℂ).functionField :=
  hBranchGroundFieldMap ℂ (Complex.exp (2 * Real.pi * Complex.I / 3))

theorem hBranchComplexCubeRoot_primitive : IsPrimitiveRoot hBranchComplexCubeRoot 3 := by
  apply IsPrimitiveRoot.map_of_injective _ (hBranchGroundFieldMap ℂ).injective
  exact Complex.isPrimitiveRoot_exp 3 (by decide)

theorem hBranchComplexKummer_degree27 :
    letI := hBranchToricFunctionField_charZero ℂ
    Module.finrank (toricScheme ℂ).functionField (KummerField (hBranchRatio ℂ)) = 27 := by
  let _ := hBranchToricFunctionField_charZero ℂ
  exact hBranchRatio_degree27 ℂ hBranchComplexCubeRoot_primitive

end Uniruledness.AbelianCover

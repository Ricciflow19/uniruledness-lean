import Uniruledness.AbelianCover.ExplicitComplexKummerGeometry

/-!
# Smooth proper products with the explicit complex threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The product of the explicit complex cover with a smooth proper
complex scheme of relative dimension `m` is smooth and proper of
relative dimension `3 + m`. -/
theorem hBranchComplexKummer_product_smoothOfRelativeDimension (m : ℕ) {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of ℂ)) [IsProper t] [SmoothOfRelativeDimension m t] :
    letI := hBranchToricFunctionField_charZero ℂ
    let z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
    IsProper (pullback.fst z t ≫ z) ∧ SmoothOfRelativeDimension (3 + m) (pullback.fst z t ≫ z) := by
  letI := hBranchToricFunctionField_charZero ℂ
  let z := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
  letI : IsProper z := toricKummerCover_proper ℂ (hBranchRatio ℂ)
  letI : SmoothOfRelativeDimension 3 z := hBranchComplexKummer_smoothOfRelativeDimension
  letI : SmoothOfRelativeDimension m (pullback.fst z t) := inferInstance
  change IsProper (pullback.fst z t ≫ z) ∧ SmoothOfRelativeDimension (3 + m) (pullback.fst z t ≫ z)
  refine ⟨inferInstance, ?_⟩
  rw [Nat.add_comm]
  exact inferInstanceAs (SmoothOfRelativeDimension (m + 3) (pullback.fst z t ≫ z))

end Uniruledness.AbelianCover

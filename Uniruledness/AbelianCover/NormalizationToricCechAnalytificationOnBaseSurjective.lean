import Uniruledness.AbelianCover.CotangentCechFamilyCycles
import Uniruledness.AbelianCover.NormalizationAnalyticCharacterCechRepresentative
import Uniruledness.AbelianCover.NormalizationToricCechAnalytificationSections

/-!
# Surjectivity of the analytification map on the toric base covers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

local instance baseAnalytificationIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance baseAnalytificationCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev P := normalizationAnalyticCotangentDirectImage.obj
private abbrev Q := normalizationCotangentPresheafOnBase ℂ
private abbrev U := toricAnalyticVertexOpen
private abbrev W := toricCechChartOpen ℂ
private abbrev F := normalizationToricCechAnalytificationOnBase

set_option maxRecDepth 3072 in
set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationToricCechAnalytificationOnBase_surjective :
    Function.Surjective (modulePresheafCechHOneMap F) := by
  let ξ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hξ : IsPrimitiveRoot ξ 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  let e := complexCubeRootParameterOfPrimitive hξ
  let M := normalizationAnalyticCotangentCharacterPresheaf e ξ
  let I := normalizationAnalyticCotangentCharacterInclusion e ξ
  apply modulePresheafCechHOneMap_surjective_of_closed_family P M I U F
  · intro J
    exact normalizationAnalyticCotangentCharacterAssembly_bijective e hξ (op (J.inf U))
  · intro a w hw
    let K := modulePresheafCechMap (I a) U
    let v : (modulePresheafCechDifferentialOne (M a) U).ker := ⟨w, hw⟩
    let z := modulePresheafCechCyclesOneMap K v
    let ω : ModulePresheafCechOne P U := z.val
    have hClosed : modulePresheafCechDifferentialOne P U ω = 0 := z.property
    have hEigen (i j : MaximalChart) (g : CoverCharacter) :
        (normalizationAnalyticCotangentCharacterDeck e g).app
          (op (({i, j} : Finset MaximalChart).inf U)) (ω i j) = cubicDeckWeight ξ a g • ω i j :=
      (w i j).property g
    obtain ⟨b, τ, hb, hRep⟩ :=
      normalizationAnalyticCotangentCharacterCech_exists_algebraic_representative hξ a ω hClosed hEigen
    exact ⟨b, τ, hb, funext fun i => funext fun j => hRep i j⟩

end

end Uniruledness.AbelianCover

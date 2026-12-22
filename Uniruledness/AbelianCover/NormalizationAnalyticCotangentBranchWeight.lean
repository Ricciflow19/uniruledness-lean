import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCharacterPresheaf
import Uniruledness.AbelianCover.NormalizationComplexScalarCharacter
import Uniruledness.AbelianCover.NormalizationCotangentDeckChart

/-!
# Inertia weights in the actual holomorphic cotangent charts
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite Set TopologicalSpace

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Y := toricComplexPoints
private abbrev V := Fin 3 → ℂ
private abbrev c (p : Z) := (normalizationComplexPoint_has_analyticChart p).choose.chart
private abbrev f := normalizationComplexProjectionTopCat

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual analytic eigensection at a branch satisfies the local
cotangent weight identity for rotation of the corresponding coordinate. -/
theorem normalizationAnalyticCotangentCharacter_branchChart_weight
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) (U : Opens Y)
    (b : holomorphicCotangentSections c (f.frameHom U))
    (hEigen : ∀ g : CoverCharacter,
      (normalizationAnalyticCotangentCharacterDeck (complexCubeRootParameterOfPrimitive hξ) g).app
        (op U) b = cubicDeckWeight ξ a g • b)
    (A : NormalizationComplexAnalyticChart) (B : Finset (Fin 3))
    (hScale : MixedCubicEncodeEquivariant B A.encode) {j : Fin 3} (hj : j ∈ B)
    (t : ZMod 3) (x : V)
    (hx : x ∈ holomorphicCotangentExtraChartDomain A.chart (f.frameHom U))
    (hg : normalizationComplexBranchMultiplier (A.radicalOrder j.castSucc)
      (complexCubeRootParameterOfPrimitive hξ t).toMul • A.chart.symm x ∈ A.chart.source) :
    let L := cubicSingleCoordinateRotation j (ξ ^ t.val)
    (normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) b (L x)).comp L =
      ξ ^ (t.val * (cubicBranchWeight a (A.radicalOrder j.castSucc) : ℕ)) •
        normalizationAnalyticCotangentChartCoordinates A (f.frameHom U) b x := by
  let e := complexCubeRootParameterOfPrimitive hξ
  let μ := (e t).toMul
  let b₀ := A.radicalOrder j.castSucc
  let g := normalizationComplexBranchMultiplier b₀ μ
  let E := normalizationComplexDeckCharacterEquiv e
  let d := E (Additive.ofMul g)
  let hU := normalizationDeck_mapsTo_toricPreimage g U
  have hEigen' := hEigen d
  have hg' : (E.symm d).toMul = g := congrArg Additive.toMul (E.symm_apply_apply (Additive.ofMul g))
  change normalizationAnalyticCotangentDeckPullback (E.symm d).toMul (f.frameHom U)
    (normalizationDeck_mapsTo_toricPreimage (E.symm d).toMul U) b =
      cubicDeckWeight ξ a d • b at hEigen'
  rw [hg'] at hEigen'
  have hC := normalizationAnalyticCotangentDeckPullback_mixedCubic A B hScale g
    (f.frameHom U) hU b x hx hg
  dsimp only at hC
  have hRot : mixedCubicCoordinateScale B (normalizationDeckRadicalRatios g A.radicalOrder) =
      cubicSingleCoordinateRotation j (ξ ^ t.val) := by
    rw [normalizationBranchInertia_mixedCoordinateScale A.radicalOrder B hj μ]
    exact congrArg (cubicSingleCoordinateRotation j) (complexCubeRootParameterOfPrimitive_value hξ t)
  have hWeight : cubicDeckWeight ξ a d = ξ ^ (t.val * (cubicBranchWeight a b₀ : ℕ)) :=
    cubicDeckWeight_branchMultiplier hξ a b₀ t
  rw [hEigen', hRot, hWeight, normalizationAnalyticCotangentChartCoordinates_smul A _ _ b x hx] at hC
  exact hC.symm

end

end Uniruledness.AbelianCover

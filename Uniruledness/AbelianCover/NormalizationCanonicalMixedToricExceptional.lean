import Uniruledness.AbelianCover.NormalizationExceptionalSingleRestriction

/-!
# The mixed canonical intersection of a toric class and an exceptional divisor
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Set Uniruledness.AppendixA

noncomputable section

local instance mixedToricExceptionalBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance mixedToricExceptionalBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev G := ULift CoverCharacter
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized canonical cube mixed pairing with each exceptional
sheet is (-3x) for the toric background xP + yQ + zH. -/
theorem normalizedCanonicalCubePairing_single_exceptional_toric (k : Fin 3)
    (hAdapted : ∀ i : R.indices,
      (∀ q ∈ (c R i).source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i)) (a : G) (x y z : ℝ) :
    let C := normalizationDeRhamEquiv_refinedAtlas R.analyticChart R.cover normalizationCanonicalCubeCurvatureClass
    let β := x • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 2) +
      y • R.adaptedToricDivisorCurvatureClass (liftCoordinates ⟨0, 1, 0⟩) +
      z • R.adaptedToricDivisorCurvatureClass (boundaryDivisor 5)
    R.adaptedMixedCurvaturePairing (rayZeroNormalRealBasis k toricProjectiveRealBasis) C (R.curvatureClass a) β /
      (-4 * Real.pi) ^ 3 = -3 * x := by
  obtain ⟨F⟩ := R.exceptionalSheetBoundaryAtlas_nonempty hAdapted a
  let P := liftCoordinates ⟨1, 0, 0⟩
  let Q := liftCoordinates ⟨0, 1, 0⟩
  let b := toricProjectiveRealBasis
  have hP : P = boundaryDivisor 2 := by funext i; fin_cases i <;> rfl
  have hQ : F.restrictDeRhamTwo (R.adaptedToricDivisorCurvatureClass Q) = 0 := by
    rw [F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass, ExceptionalSheetBoundaryAtlas.boundaryDeRhamTwo,
      toricRayZeroDivisorCurvatureClass_basisQ, map_zero]
  have hH := F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass_branch
  dsimp only
  rw [F.mixedCurvaturePairing_single_exceptional k b hAdapted, F.restrictDeRhamTwo_canonicalCube,
    ← hP, map_add, map_add, map_smul, map_smul, map_smul, hQ, hH,
    F.restrictDeRhamTwo_adaptedToricDivisorCurvatureClass, smul_zero, smul_zero, add_zero, add_zero]
  let U := F.boundaryDeRhamTwo P
  have hPair : F.surfacePairing b ((-3 : ℤ) • U) (x • U) = (-3 : ℝ) * x * (4 * Real.pi) ^ 2 := by
    change F.surfacePairingLinear b (x • U) ((-3 : ℤ) • U) = _
    rw [map_zsmul]
    change (-3 : ℤ) • F.surfacePairing b U (x • U) = _
    rw [F.surfacePairing_comm b U (x • U)]
    change (-3 : ℤ) • F.surfacePairingLinear b U (x • U) = _
    rw [map_smul]
    change (-3 : ℤ) • (x • F.surfacePairing b U U) = _
    rw [F.surfacePairing_boundaryP_squared]
    norm_num [zsmul_eq_mul, smul_eq_mul]
    ring
  rw [hPair]
  field_simp [Real.pi_ne_zero]

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover

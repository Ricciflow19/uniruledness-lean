import Uniruledness.AbelianCover.CanonicalCubeRationalFrames
import Uniruledness.AbelianCover.ExceptionalWallConormalDegrees

/-!
# Degree of the canonical correction on the actual lifted walls
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the toric canonical correction has degree minus
three on each exceptional wall lifted inside a split sheet. -/
theorem hBranchNormalization_canonicalCorrection_liftedWallDegrees {ζ : K}
    (hζ : IsPrimitiveRoot ζ 3) {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let B := (Scheme.Modules.pullback p).obj (cocycleGluedModule K (divisorUnitCocycle K canonicalCubeBaseDivisor))
    ∃ c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z),
      (∀ g, IsClosedImmersion (c g)) ∧ (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∀ g, ∃ E : WallAffineFrames K ((Scheme.Modules.pullback (c g)).obj B),
        wallLineBundleDegree K E = -3 ∧ (wallLineBundleDegree K E : ZMod 2) = 1 := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  obtain ⟨_, c, _, _, hImm, hMap, _, _⟩ :=
    hBranchNormalization_exceptionalWallConormalDegreesWithSheetFrames K hζ hω
  refine ⟨c, hImm, hMap, fun g => ?_⟩
  let E := pulledBackDivisor_liftedWallFrames K p canonicalCubeBaseDivisor 0 (c g) (hMap g)
  have h : wallLineBundleDegree K E = -3 := by
    rw [pulledBackDivisor_liftedWallDegree K p canonicalCubeBaseDivisor 0 (c g) (hMap g) E,
      canonicalCubeBaseDivisor_coordinates, wallNumericalClass_eq_curveClass] <;> decide
  refine ⟨E, h, ?_⟩
  rw [h] <;> decide

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ExplicitComplexKummerCanonical
import Uniruledness.AbelianCover.ExceptionalWallConormalDegrees
import Uniruledness.AbelianCover.WallLaurentCircleIntegral

/-!
# Contour periods on the actual lifted wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

local instance complexWallIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance complexWallCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)

/-- The complex period of the logarithmic derivative in two affine wall frames. -/
def wallTransitionPeriod {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) (r : ℝ) : ℂ :=
  let u := specStructureModuleIsoUnit ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
  ∮ z in C((0 : ℂ), r), deriv (complexLaurentValue u) z / complexLaurentValue u z

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The logarithmic transition of the actual canonical cube on each
lifted wall has period (-6πi) in any algebraic affine frames. -/
theorem hBranchComplexKummer_canonicalCube_wallTransitionPeriod :
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M)) {r : ℝ}, 0 < r →
        wallTransitionPeriod E r = -6 * (Real.pi : ℂ) * Complex.I := by
  obtain ⟨c, hc, hp, hd⟩ := hBranchComplexKummer_canonicalCube_liftedWallDegrees
  refine ⟨c, hc, hp, fun a E r hr => ?_⟩
  obtain ⟨F, hF, _⟩ := hd a
  have hE := (wallLineBundleDegree_eq ℂ E F).trans hF
  unfold wallTransitionPeriod
  rw [integral_wallLineBundle_transition_degree E hr, hE]
  push_cast
  ring

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional conormal transition on a lifted wall has period
(4πi) on its own sheet and zero on the other sheets. -/
theorem hBranchComplexKummer_exceptionalConormal_wallTransitionPeriods :
    ∃ (s : ULift.{0} CoverCharacter → (rayBoundary ℂ 0 ⟶ Z))
      (c : ULift.{0} CoverCharacter → (wallCurve ℂ 0 ⟶ Z)),
      (∀ a, IsClosedImmersion (s a)) ∧ (∀ a, IsClosedImmersion (c a)) ∧
      (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a b (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj
        (closedSubschemeIdealModule (s b).ker))) {r : ℝ}, 0 < r →
        wallTransitionPeriod E r = if a = b then 4 * (Real.pi : ℂ) * Complex.I else 0 := by
  obtain ⟨s, c, hs, hc, hp, hd⟩ := hBranchNormalization_exceptionalWallConormalDegrees ℂ
    (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive
  refine ⟨s, c, hs, hc, hp, fun a b E r hr => ?_⟩
  obtain ⟨F, hF⟩ := hd a b
  have hE := wallLineBundleDegree_eq ℂ E F
  unfold wallTransitionPeriod
  rw [integral_wallLineBundle_transition_degree E hr, hE]
  split_ifs with he
  · rw [if_pos he] at hF
    have h : wallLineBundleDegree ℂ F = 2 := by omega
    rw [h]
    push_cast
    ring
  · rw [if_neg he] at hF
    have h : wallLineBundleDegree ℂ F = 0 := by omega
    rw [h]
    simp

end

end Uniruledness.AbelianCover

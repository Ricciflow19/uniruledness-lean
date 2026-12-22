import Uniruledness.AbelianCover.WallChernCutoffConnection

/-!
# Curvature integrals on the canonical and conormal wall lines
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

local instance wallCurvatureIntegralBase : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ

local instance wallCurvatureIntegralCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The radial curvature model for the actual canonical cube has
integral `-6πi` on every lift of the distinguished wall. -/
theorem hBranchComplexKummer_canonicalCube_wallCutoffCurvature :
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M)),
        wallLineCutoffCurvaturePeriod E = -6 * (Real.pi : ℂ) * Complex.I := by
  obtain ⟨c, hc, hp, hPeriod⟩ := hBranchComplexKummer_canonicalCube_wallTransitionPeriod
  refine ⟨c, hc, hp, fun a E => ?_⟩
  exact (wallLineCutoffCurvaturePeriod_eq_transitionPeriod E (zero_lt_one : (0 : ℝ) < 1)).trans
    (hPeriod a E zero_lt_one)

set_option backward.isDefEq.respectTransparency false in
/-- The radial curvature model for the exceptional conormal line
has integral `4πi` on its own sheet and zero on the other sheets. -/
theorem hBranchComplexKummer_exceptionalConormal_wallCutoffCurvatures :
    ∃ (s : ULift.{0} CoverCharacter → (rayBoundary ℂ 0 ⟶ Z))
      (c : ULift.{0} CoverCharacter → (wallCurve ℂ 0 ⟶ Z)),
      (∀ a, IsClosedImmersion (s a)) ∧ (∀ a, IsClosedImmersion (c a)) ∧
      (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a b (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj
        (closedSubschemeIdealModule (s b).ker))),
        wallLineCutoffCurvaturePeriod E = if a = b then 4 * (Real.pi : ℂ) * Complex.I else 0 := by
  obtain ⟨s, c, hs, hc, hp, hPeriod⟩ := hBranchComplexKummer_exceptionalConormal_wallTransitionPeriods
  refine ⟨s, c, hs, hc, hp, fun a b E => ?_⟩
  exact (wallLineCutoffCurvaturePeriod_eq_transitionPeriod E (zero_lt_one : (0 : ℝ) < 1)).trans
    (hPeriod a b E zero_lt_one)

end

end Uniruledness.AbelianCover

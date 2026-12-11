import Uniruledness.AbelianCover.ExplicitWallChernPeriods
import Uniruledness.AbelianCover.WallClutchingStokes

/-!
# Curvature periods of connections in wall frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Complex MeasureTheory Metric Set Uniruledness.AppendixA
open scoped Interval

noncomputable section

/-- The curvature integral in one normalized unit disk of a wall. -/
def wallDiskCurvature (f : ℂ → ℂ) : ℂ :=
  ∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
    (r : ℂ) * complexFormExteriorDerivative (fderiv ℝ f (circleMap 0 r t))

/-- Connection coefficients in the two affine frames have the specified
logarithmic transition on the circle where the two disks meet. -/
def wallConnectionCompatible {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) (f₀ f₁ : ℂ → ℂ) : Prop :=
  let u := specStructureModuleIsoUnit
    ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
  EqOn (fun z => f₀ z + z⁻¹ ^ 2 * f₁ z⁻¹)
    (fun z => deriv (complexLaurentValue u) z / complexLaurentValue u z) (sphere (0 : ℂ) 1)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The total curvature in compatible wall frames equals the contour period
of their algebraic transition. -/
theorem wallConnection_curvature_eq_transitionPeriod {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) {f₀ f₁ : ℂ → ℂ} (h₀ : ContDiff ℝ 1 f₀) (h₁ : ContDiff ℝ 1 f₁)
    (h : wallConnectionCompatible E f₀ f₁) :
    wallDiskCurvature f₀ + wallDiskCurvature f₁ = wallTransitionPeriod E 1 := by
  unfold wallDiskCurvature wallTransitionPeriod
  unfold wallConnectionCompatible at h
  exact circleClutching_curvature_disk_sum_eq_period h₀ h₁ h

local instance wallConnectionBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance wallConnectionBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every compatible connection on the canonical cube of the normalized
cover has the prescribed total curvature on each lifted wall. -/
theorem hBranchComplexKummer_canonicalCube_wallConnectionCurvature :
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M)) {f₀ f₁ : ℂ → ℂ},
        ContDiff ℝ 1 f₀ → ContDiff ℝ 1 f₁ → wallConnectionCompatible E f₀ f₁ →
        wallDiskCurvature f₀ + wallDiskCurvature f₁ = -6 * (Real.pi : ℂ) * Complex.I := by
  obtain ⟨c, hc, hp, hPeriod⟩ := hBranchComplexKummer_canonicalCube_wallTransitionPeriod
  exact ⟨c, hc, hp, fun a E _ _ h₀ h₁ h =>
    (wallConnection_curvature_eq_transitionPeriod E h₀ h₁ h).trans (hPeriod a E zero_lt_one)⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compatible conormal connections have curvature period (4πi)
on the specified sheet and zero on the other lifted walls. -/
theorem hBranchComplexKummer_exceptionalConormal_wallConnectionCurvatures :
    ∃ (s : ULift.{0} CoverCharacter → (rayBoundary ℂ 0 ⟶ Z))
      (c : ULift.{0} CoverCharacter → (wallCurve ℂ 0 ⟶ Z)),
      (∀ a, IsClosedImmersion (s a)) ∧ (∀ a, IsClosedImmersion (c a)) ∧
      (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a b (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj
        (closedSubschemeIdealModule (s b).ker))) {f₀ f₁ : ℂ → ℂ},
        ContDiff ℝ 1 f₀ → ContDiff ℝ 1 f₁ → wallConnectionCompatible E f₀ f₁ →
        wallDiskCurvature f₀ + wallDiskCurvature f₁ = if a = b then 4 * (Real.pi : ℂ) * Complex.I else 0 := by
  obtain ⟨s, c, hs, hc, hp, hPeriod⟩ := hBranchComplexKummer_exceptionalConormal_wallTransitionPeriods
  exact ⟨s, c, hs, hc, hp, fun a b E _ _ h₀ h₁ h =>
    (wallConnection_curvature_eq_transitionPeriod E h₀ h₁ h).trans (hPeriod a b E zero_lt_one)⟩

end

end Uniruledness.AbelianCover

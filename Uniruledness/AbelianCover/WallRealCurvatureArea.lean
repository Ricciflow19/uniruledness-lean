import Uniruledness.AbelianCover.ComplexDiskAreaIntegral
import Uniruledness.AbelianCover.ExceptionalWallConormalDegrees
import Uniruledness.AbelianCover.WallRealHermitianCurvature

/-!
# Wall line degrees as area integrals of real curvature
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory MeasureTheory Metric Uniruledness.AppendixA
open scoped ContDiff

noncomputable section

/-- The two unit-disk area integrals computing the real curvature period
of a Hermitian line over the wall. -/
def wallHermitianCurvatureIntegral (m₀ m₁ : ℂ → ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) *
    ((∫ z in ball (0 : ℂ) 1,
      extDeriv (complexPotentialOneForm (fun y => Real.log (m₀ y))) z ![(1 : ℂ), Complex.I]) +
      (∫ z in ball (0 : ℂ) 1,
        extDeriv (complexPotentialOneForm (fun y => Real.log (m₁ y))) z ![(1 : ℂ), Complex.I]))

/-- The curvature period in the complex plane area measure is the
algebraic line bundle degree in the chosen affine frames. -/
theorem wallHermitianCurvatureIntegral_eq_degree {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) {m₀ m₁ : ℂ → ℝ}
    (h₀ : ContDiff ℝ 2 m₀) (h₁ : ContDiff ℝ 2 m₁)
    (hP₀ : ∀ z, 0 < m₀ z) (hP₁ : ∀ z, 0 < m₁ z)
    (hMetric : wallHermitianDensityTransition E m₀ m₁) :
    wallHermitianCurvatureIntegral m₀ m₁ = (wallLineBundleDegree ℂ E : ℝ) := by
  unfold wallHermitianCurvatureIntegral
  rw [← realPotentialDiskCurvature_eq_integral_unitDisk (h₀.log (fun y => (hP₀ y).ne')),
    ← realPotentialDiskCurvature_eq_integral_unitDisk (h₁.log (fun y => (hP₁ y).ne'))]
  exact wallHermitianDensity_realCurvature_eq_degree E h₀ h₁ hP₀ hP₁ hMetric

local instance wallCurvatureAreaBaseIntegral : IsIntegral (toricScheme ℂ) :=
  toricScheme_isIntegral ℂ

local instance wallCurvatureAreaBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical cube admits Hermitian metrics on every lifted wall
whose normalized area curvature integral is minus three. -/
theorem hBranchComplexKummer_canonicalCube_wallCurvatureIntegrals :
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a, ∃ (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M))
        (m₀ m₁ : ℂ → ℝ), ContDiff ℝ ∞ m₀ ∧ ContDiff ℝ ∞ m₁ ∧
        (∀ z, 0 < m₀ z) ∧ (∀ z, 0 < m₁ z) ∧ wallHermitianDensityTransition E m₀ m₁ ∧
        wallHermitianCurvatureIntegral m₀ m₁ = -3 := by
  obtain ⟨c, hc, hp, hd⟩ := hBranchComplexKummer_canonicalCube_liftedWallDegrees
  refine ⟨c, hc, hp, fun a => ?_⟩
  obtain ⟨E, hE, _⟩ := hd a
  obtain ⟨m₀, m₁, h₀, h₁, hP₀, hP₁, hMetric⟩ := exists_wallHermitianDensityTransition E
  refine ⟨E, m₀, m₁, h₀, h₁, hP₀, hP₁, hMetric, ?_⟩
  rw [wallHermitianCurvatureIntegral_eq_degree E (h₀.of_le (by simp)) (h₁.of_le (by simp))
    hP₀ hP₁ hMetric, hE]
  norm_num

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional conormal curvature periods are two on the
corresponding lifted wall and zero on the other lifted walls. -/
theorem hBranchComplexKummer_exceptionalConormal_wallCurvatureIntegrals :
    ∃ (s : ULift.{0} CoverCharacter → (rayBoundary ℂ 0 ⟶ Z))
      (c : ULift.{0} CoverCharacter → (wallCurve ℂ 0 ⟶ Z)),
      (∀ a, IsClosedImmersion (s a)) ∧ (∀ a, IsClosedImmersion (c a)) ∧
      (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a b, ∃ (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj
        (closedSubschemeIdealModule (s b).ker))) (m₀ m₁ : ℂ → ℝ),
        ContDiff ℝ ∞ m₀ ∧ ContDiff ℝ ∞ m₁ ∧ (∀ z, 0 < m₀ z) ∧ (∀ z, 0 < m₁ z) ∧
        wallHermitianDensityTransition E m₀ m₁ ∧
        wallHermitianCurvatureIntegral m₀ m₁ = if a = b then 2 else 0 := by
  obtain ⟨s, c, hs, hc, hp, hd⟩ := hBranchNormalization_exceptionalWallConormalDegrees ℂ
    (Complex.isPrimitiveRoot_exp 3 (by decide)) hBranchComplexCubeRoot_primitive
  refine ⟨s, c, hs, hc, hp, fun a b => ?_⟩
  obtain ⟨E, hE⟩ := hd a b
  obtain ⟨m₀, m₁, h₀, h₁, hP₀, hP₁, hMetric⟩ := exists_wallHermitianDensityTransition E
  refine ⟨E, m₀, m₁, h₀, h₁, hP₀, hP₁, hMetric, ?_⟩
  rw [wallHermitianCurvatureIntegral_eq_degree E (h₀.of_le (by simp)) (h₁.of_le (by simp))
    hP₀ hP₁ hMetric]
  split_ifs with hab
  · rw [if_pos hab] at hE
    have hDegree : wallLineBundleDegree ℂ E = 2 := by omega
    exact_mod_cast hDegree
  · rw [if_neg hab] at hE
    have hDegree : wallLineBundleDegree ℂ E = 0 := by omega
    exact_mod_cast hDegree

end

end Uniruledness.AbelianCover

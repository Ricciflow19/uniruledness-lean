import Uniruledness.AbelianCover.NormalizationWallCanonicalCubeDensity
import Uniruledness.AbelianCover.WallRealCurvatureArea

/-!
# The real canonical cube curvature period on the actual exceptional wall
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Metric Set Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ

local instance normalizationWallCurvature_charted : ChartedSpace V normalizationComplexPoints :=
  normalizationComplexAnalyticChartedSpace

private theorem wallHermitianCurvatureIntegral_mul_normSq_right (m₀ m₁ : ℂ → ℝ) (a : ℂ) (ha : a ≠ 0)
    (h₁ : ContDiff ℝ 2 m₁) (hP₁ : ∀ z, 0 < m₁ z) :
    wallHermitianCurvatureIntegral m₀ (fun z => m₁ z * Complex.normSq a) =
      wallHermitianCurvatureIntegral m₀ m₁ := by
  have h : extDeriv (complexPotentialOneForm (fun z => Real.log (m₁ z * Complex.normSq a))) =
      extDeriv (complexPotentialOneForm (fun z => Real.log (m₁ z))) := by
    funext z
    exact hermitianCurvature_eq_of_holomorphic_frame_change (g := fun _ => a)
      h₁.contDiffAt (hP₁ z) analyticAt_const ha
  unfold wallHermitianCurvatureIntegral
  rw [h]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A reference canonical cube metric on the normalization has period
minus three on the actual holomorphic exceptional-wall lift, matching
the algebraic degree of the canonical cube on a lifted wall. -/
theorem normalizationExceptionalWall_canonicalCubeCurvatureIntegral_eq_degree
    {M : (wallCurve ℂ 0).Modules} (E : WallAffineFrames ℂ M) (hDegree : wallLineBundleDegree ℂ E = -3)
    (q : normalizationComplexPoints → V → ℝ)
    (hq : ∀ a, ContDiffOn ℝ 2 (q a) (chartAt V a).target)
    (hqPos : ∀ a, ∀ y ∈ (chartAt V a).target, 0 < q a y)
    (hFrame : ∀ a b : normalizationComplexPoints, ∀ x ∈ (chartAt V a).source, x ∈ (chartAt V b).source →
      q a (chartAt V a x) = q b (chartAt V b x) * Complex.normSq
        (((complexChartTransitionMatrix ((chartAt V a).symm.trans (chartAt V b)) (chartAt V a x)).det⁻¹) ^ 3)) :
    wallHermitianCurvatureIntegral
      (normalizationExceptionalWallCanonicalCubeDensity q 0)
      (normalizationExceptionalWallCanonicalCubeDensity q 1) = (wallLineBundleDegree ℂ E : ℝ) := by
  let m₀ := normalizationExceptionalWallCanonicalCubeDensity q 0
  let m₁ := normalizationExceptionalWallCanonicalCubeDensity q 1
  let u := specStructureModuleIsoUnit
    ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
  obtain ⟨a, n, ha, hMono⟩ := laurentUnit_monomial ℂ u
  have hn : n = -3 := by
    change orderAtChartOrigin ℂ (u : LaurentPolynomial ℂ) = -3 at hDegree
    rwa [hMono, orderAtChartOrigin_C_mul_T ℂ a ha n] at hDegree
  have h₀ : ContDiff ℝ 2 m₀ := normalizationExceptionalWallCanonicalCubeDensity_contDiff q hq hFrame 0
  have h₁ : ContDiff ℝ 2 m₁ := normalizationExceptionalWallCanonicalCubeDensity_contDiff q hq hFrame 1
  have hP₀ : ∀ z, 0 < m₀ z := normalizationExceptionalWallCanonicalCubeDensity_pos q hqPos 0
  have hP₁ : ∀ z, 0 < m₁ z := normalizationExceptionalWallCanonicalCubeDensity_pos q hqPos 1
  let m₁' (z : ℂ) := m₁ z * Complex.normSq a
  have hMetric : wallHermitianDensityTransition E m₀ m₁' := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      simpa using hz
    filter_upwards [(isOpen_ne : IsOpen {v : ℂ | v ≠ 0}).eventually_mem hz₀] with v hv
    change m₁ v⁻¹ * Complex.normSq a = m₀ v * Complex.normSq (complexLaurentValue u v)
    have hChange : m₁ v⁻¹ = m₀ v * Complex.normSq ((-v⁻¹) ^ 3) :=
      normalizationExceptionalWallCanonicalCubeDensity_change q v hv
    have hNorm : Complex.normSq ((-v⁻¹) ^ 3) = Complex.normSq (v ^ (-3 : ℤ)) := by
      calc
        _ = Complex.normSq ((v⁻¹) ^ 3) := by rw [map_pow, map_pow, Complex.normSq_neg]
        _ = _ := congrArg Complex.normSq (by
          rw [zpow_neg]
          exact inv_pow v 3)
    rw [hChange, hNorm, hMono, complexLaurentValue_monomial, hn, map_mul]
    ring
  have h := wallHermitianCurvatureIntegral_eq_degree E h₀ (h₁.mul contDiff_const) hP₀
    (fun z => mul_pos (hP₁ z) (Complex.normSq_pos.mpr ha)) hMetric
  change wallHermitianCurvatureIntegral m₀ m₁ = _
  exact (wallHermitianCurvatureIntegral_mul_normSq_right m₀ m₁ a ha h₁ hP₁).symm.trans h

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ComplexPotentialDiskCurvature
import Uniruledness.AbelianCover.RadialHermitianDensity
import Uniruledness.AbelianCover.WallHermitianConnectionPeriods

/-!
# Real curvature and algebraic degree on the lifted wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Complex Filter Metric Set Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

/-- Positive line densities in two wall charts obey the squared norm
transition on a neighborhood of their common unit circle. -/
def wallHermitianDensityTransition {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) (m₀ m₁ : ℂ → ℝ) : Prop :=
  ∀ z ∈ sphere (0 : ℂ) 1,
    let u := specStructureModuleIsoUnit
      ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
    (fun v => m₁ v⁻¹) =ᶠ[𝓝 z] fun v => m₀ v * Complex.normSq (complexLaurentValue u v)

private theorem complexCurvature_normalized_re (z : ℂ) :
    (z / (2 * (Real.pi : ℂ) * Complex.I)).re = z.im / (2 * Real.pi) := by
  simp [Complex.div_re, Complex.normSq, Complex.mul_re, Complex.mul_im]
  field_simp [Real.pi_ne_zero]

/-- The real conjugate-potential curvature of compatible Hermitian line
densities, normalized by minus four pi, computes the wall line degree. -/
theorem wallHermitianDensity_realCurvature_eq_degree {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) {m₀ m₁ : ℂ → ℝ}
    (h₀ : ContDiff ℝ 2 m₀) (h₁ : ContDiff ℝ 2 m₁)
    (hP₀ : ∀ z, 0 < m₀ z) (hP₁ : ∀ z, 0 < m₁ z)
    (hMetric : wallHermitianDensityTransition E m₀ m₁) :
    -(1 / (4 * Real.pi)) * (realPotentialDiskCurvature (fun y => Real.log (m₀ y)) +
      realPotentialDiskCurvature (fun y => Real.log (m₁ y))) = (wallLineBundleDegree ℂ E : ℝ) := by
  have hIm (m : ℂ → ℝ) (hm : ContDiff ℝ 2 m) (hp : ∀ z, 0 < m z) :
      (wallDiskCurvature (wallHermitianConnectionDz m)).im =
        -(1 / 2 : ℝ) * realPotentialDiskCurvature (fun y => Real.log (m y)) :=
    complexPotentialDz_negative_diskCurvature_im (hm.log (fun y => (hp y).ne'))
  have hC := congrArg Complex.re
    (wallHermitianConnection_normalizedCurvature_eq_degree E h₀ h₁ hP₀ hP₁ hMetric)
  rw [complexCurvature_normalized_re, Complex.add_im, hIm m₀ h₀ hP₀, hIm m₁ h₁ hP₁] at hC
  simp only [Complex.intCast_re] at hC
  convert hC using 1
  ring

/-- The Laurent monomial transition of any wall line admits smooth
positive Hermitian densities in its two affine frames. -/
theorem exists_wallHermitianDensityTransition {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) :
    ∃ m₀ m₁ : ℂ → ℝ, ContDiff ℝ ∞ m₀ ∧ ContDiff ℝ ∞ m₁ ∧
      (∀ z, 0 < m₀ z) ∧ (∀ z, 0 < m₁ z) ∧ wallHermitianDensityTransition E m₀ m₁ := by
  let u := specStructureModuleIsoUnit
    ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
  obtain ⟨a, n, ha, haMono⟩ := laurentUnit_monomial ℂ u
  let m₀ := radialHermitianDensity (-n)
  let m₁ (z : ℂ) := Complex.normSq a * m₀ z
  have hNorm : 0 < Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr ha) 2
  refine ⟨m₀, m₁, radialHermitianDensity_contDiff _ _,
    contDiff_const.mul (radialHermitianDensity_contDiff _ _),
    radialHermitianDensity_pos _, fun z => mul_pos hNorm (radialHermitianDensity_pos _ z), ?_⟩
  intro z hz
  have hz₀ : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one (by simpa using hz)
  filter_upwards [(isOpen_ne : IsOpen {v : ℂ | v ≠ 0}).eventually_mem hz₀] with v hv
  change m₁ v⁻¹ = m₀ v * Complex.normSq (complexLaurentValue u v)
  rw [haMono, complexLaurentValue_monomial]
  exact radialHermitianDensity_inv_mul_normSq_monomial a v n hv

local instance wallRealHermitianBaseIntegral : IsIntegral (toricScheme ℂ) :=
  toricScheme_isIntegral ℂ

local instance wallRealHermitianBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- Each actual lifted wall of the canonical cube admits smooth
Hermitian disk densities whose real normalized curvature integral is minus three. -/
theorem hBranchComplexKummer_canonicalCube_realCurvature_liftedWalls :
    let M := schemeCanonicalCube ℂ (p ≫ toricStructureMap ℂ) 3
    ∃ c : CoverCharacter → (wallCurve ℂ 0 ⟶ Z),
      (∀ a, IsClosedImmersion (c a)) ∧ (∀ a, c a ≫ p = wallCurveInclusion ℂ 0) ∧
      ∀ a, ∃ (E : WallAffineFrames ℂ ((Scheme.Modules.pullback (c a)).obj M))
        (m₀ m₁ : ℂ → ℝ), ContDiff ℝ ∞ m₀ ∧ ContDiff ℝ ∞ m₁ ∧
        (∀ z, 0 < m₀ z) ∧ (∀ z, 0 < m₁ z) ∧ wallHermitianDensityTransition E m₀ m₁ ∧
        -(1 / (4 * Real.pi)) * (realPotentialDiskCurvature (fun y => Real.log (m₀ y)) +
          realPotentialDiskCurvature (fun y => Real.log (m₁ y))) = -3 := by
  obtain ⟨c, hc, hp, hDegree⟩ := hBranchComplexKummer_canonicalCube_liftedWallDegrees
  refine ⟨c, hc, hp, ?_⟩
  intro a
  obtain ⟨E, hDeg, _⟩ := hDegree a
  obtain ⟨m₀, m₁, h₀, h₁, hP₀, hP₁, hMetric⟩ := exists_wallHermitianDensityTransition E
  refine ⟨E, m₀, m₁, h₀, h₁, hP₀, hP₁, hMetric, ?_⟩
  rw [wallHermitianDensity_realCurvature_eq_degree E (h₀.of_le (by simp)) (h₁.of_le (by simp))
    hP₀ hP₁ hMetric, hDeg]
  norm_num

end

end Uniruledness.AbelianCover

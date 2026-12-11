import Uniruledness.AbelianCover.ComplexHermitianConnection
import Uniruledness.AbelianCover.WallConnectionCurvaturePeriods

/-!
# Hermitian metric curvature in two algebraic wall frames
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set Uniruledness.AppendixA
open scoped Topology

noncomputable section

/-- The negative Chern connection coefficient, used with the curvature
normalization (1/(2πi)). -/
def wallHermitianConnectionDz (m : ℂ → ℝ) (z : ℂ) : ℂ :=
  -complexPotentialDz (fun w => Real.log (m w)) z

/-- The canonical cube has the inverse cube of the determinant metric
density, so its normalized connection coefficient is three times the
coefficient obtained from the logarithm of the determinant density. -/
theorem wallCanonicalCubeConnection_logDensity {m : ℂ → ℝ} {z : ℂ}
    (hm : DifferentiableAt ℝ m z) (hp : 0 < m z) :
    wallHermitianConnectionDz (fun w => ((m w)⁻¹) ^ 3) z =
      (3 : ℂ) * complexPotentialDz (fun w => Real.log (m w)) z := by
  have hEq : (fun w => Real.log (((m w)⁻¹) ^ 3)) = fun w => (-3 : ℝ) * Real.log (m w) := by
    funext w
    rw [Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [wallHermitianConnectionDz, hEq, complexPotentialDz_const_mul (-3) (hm.log hp.ne')]
  push_cast
  ring

theorem wallHermitianConnectionDz_contDiff {m : ℂ → ℝ}
    (hm : ContDiff ℝ 2 m) (hp : ∀ z, 0 < m z) : ContDiff ℝ 1 (wallHermitianConnectionDz m) := by
  let f (z : ℂ) := Real.log (m z)
  have hF : ContDiff ℝ 2 f := hm.log (fun z => (hp z).ne')
  have hD : ContDiff ℝ 1 (fderiv ℝ f) := hF.fderiv_right (by norm_num)
  have h₁ : ContDiff ℝ 1 (fun z => (fderiv ℝ f z 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hD.clm_apply contDiff_const)
  have hI : ContDiff ℝ 1 (fun z => (fderiv ℝ f z Complex.I : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hD.clm_apply contDiff_const)
  exact ((h₁.sub (contDiff_const.mul hI)).div_const _).neg

private theorem complexLaurentUnit_analyticAt_ne_zero (u : (LaurentPolynomial ℂ)ˣ)
    {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (complexLaurentValue u) z ∧ complexLaurentValue u z ≠ 0 := by
  obtain ⟨a, n, ha, h⟩ := laurentUnit_monomial ℂ u
  rw [h, funext (complexLaurentValue_monomial a n)]
  have hPow : AnalyticAt ℂ (fun w : ℂ => w ^ n) z := by
    have hId : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
    cases n with
    | ofNat k =>
      change AnalyticAt ℂ (fun w : ℂ => w ^ (k : ℤ)) z
      simp only [zpow_natCast]
      exact hId.pow k
    | negSucc k =>
      have hP : AnalyticAt ℂ (fun w : ℂ => w ^ (k + 1)) z := hId.pow (k + 1)
      rw [show (fun w : ℂ => w ^ Int.negSucc k) = (fun w => (1 : ℂ) / w ^ (k + 1)) by
        funext w
        simp [zpow_negSucc, one_div]]
      exact (analyticAt_const (v := (1 : ℂ))).div hP (pow_ne_zero _ hz)
  exact ⟨analyticAt_const.mul hPow, mul_ne_zero ha (zpow_ne_zero _ hz)⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The metric of the right frame, expressed in the left coordinate,
is multiplied by the squared norm of the frame transition. This gives
the logarithmic gluing law for the normalized connection coefficients. -/
theorem wallHermitianConnectionDz_compatible {w : WallIndex} {M : (wallCurve ℂ w).Modules}
    (E : WallAffineFrames ℂ M) {m₀ m₁ : ℂ → ℝ}
    (h₀ : Differentiable ℝ m₀) (h₁ : Differentiable ℝ m₁) (hP₁ : ∀ z, 0 < m₁ z)
    (hMetric : ∀ z ∈ sphere (0 : ℂ) 1,
      let u := specStructureModuleIsoUnit
        ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
      (fun v => m₁ v⁻¹) =ᶠ[𝓝 z] fun v => m₀ v * Complex.normSq (complexLaurentValue u v))
    (hP₀ : ∀ z, 0 < m₀ z) :
    wallConnectionCompatible E (wallHermitianConnectionDz m₀) (wallHermitianConnectionDz m₁) := by
  intro z hz
  let u := specStructureModuleIsoUnit
    ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
  let g := complexLaurentValue u
  have hZ : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one (by simpa only [mem_sphere, dist_self] using hz)
  have hG := complexLaurentUnit_analyticAt_ne_zero u hZ
  have hInv : HasDerivAt (fun v : ℂ => v⁻¹) (-1 / z ^ 2) z := (hasDerivAt_id z).inv hZ
  have hL : DifferentiableAt ℝ (fun v => Real.log (m₁ v)) z⁻¹ := (h₁ _).log (hP₁ _).ne'
  have hM : (fun v => Real.log (m₁ v⁻¹)) =ᶠ[𝓝 z] fun v => Real.log (m₀ v * Complex.normSq (g v)) :=
    (hMetric z hz).mono (fun _ h => congrArg Real.log h)
  have hD := (hM.fderiv (𝕜 := ℝ)).self_of_nhds
  have hChange := hermitianConnectionDz_change (h₀ z) (hP₀ z) hG.1 hG.2
  have hComp := complexPotentialDz_comp hL hInv
  change complexPotentialDz (fun v => Real.log (m₁ v⁻¹)) z =
    complexPotentialDz (fun v => Real.log (m₁ v)) z⁻¹ * (-1 / z ^ 2) at hComp
  have hF : complexPotentialDz (fun v => Real.log (m₁ v⁻¹)) z =
      complexPotentialDz (fun v => Real.log (m₀ v)) z + deriv g z / g z := by
    change complexPotentialDz (fun v => Real.log (m₀ v * Complex.normSq (g v))) z = _ at hChange
    simpa only [complexPotentialDz, hD] using hChange
  change -complexPotentialDz (fun v => Real.log (m₀ v)) z +
      z⁻¹ ^ 2 * -complexPotentialDz (fun v => Real.log (m₁ v)) z⁻¹ = deriv g z / g z
  rw [hComp] at hF
  have hPower : (-1 : ℂ) / z ^ 2 = -(z⁻¹ ^ 2) := by field_simp [hZ]
  rw [hPower] at hF
  linear_combination hF

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each wall the total curvature of any compatible positive
twice continuously differentiable Hermitian weights gives the
contour period of the algebraic frame transition. -/
theorem wallHermitianConnection_curvature_eq_transitionPeriod {w : WallIndex}
    {M : (wallCurve ℂ w).Modules} (E : WallAffineFrames ℂ M) {m₀ m₁ : ℂ → ℝ}
    (h₀ : ContDiff ℝ 2 m₀) (h₁ : ContDiff ℝ 2 m₁)
    (hP₀ : ∀ z, 0 < m₀ z) (hP₁ : ∀ z, 0 < m₁ z)
    (hMetric : ∀ z ∈ sphere (0 : ℂ) 1,
      let u := specStructureModuleIsoUnit
        ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
      (fun v => m₁ v⁻¹) =ᶠ[𝓝 z] fun v => m₀ v * Complex.normSq (complexLaurentValue u v)) :
    wallDiskCurvature (wallHermitianConnectionDz m₀) + wallDiskCurvature (wallHermitianConnectionDz m₁) =
      wallTransitionPeriod E 1 :=
  wallConnection_curvature_eq_transitionPeriod E
    (wallHermitianConnectionDz_contDiff h₀ hP₀) (wallHermitianConnectionDz_contDiff h₁ hP₁)
    (wallHermitianConnectionDz_compatible E (h₀.differentiable (by norm_num))
      (h₁.differentiable (by norm_num)) hP₁ hMetric hP₀)

/-- The Hermitian curvature integral divided by `2πi` agrees with the
algebraic degree of the line bundle on the wall curve. -/
theorem wallHermitianConnection_normalizedCurvature_eq_degree {w : WallIndex}
    {M : (wallCurve ℂ w).Modules} (E : WallAffineFrames ℂ M) {m₀ m₁ : ℂ → ℝ}
    (h₀ : ContDiff ℝ 2 m₀) (h₁ : ContDiff ℝ 2 m₁)
    (hP₀ : ∀ z, 0 < m₀ z) (hP₁ : ∀ z, 0 < m₁ z)
    (hMetric : ∀ z ∈ sphere (0 : ℂ) 1,
      let u := specStructureModuleIsoUnit
        ((wallFrameOnLaurent ℂ 1 (E 1)).symm ≪≫ wallFrameOnLaurent ℂ 0 (E 0))
      (fun v => m₁ v⁻¹) =ᶠ[𝓝 z] fun v => m₀ v * Complex.normSq (complexLaurentValue u v)) :
    (wallDiskCurvature (wallHermitianConnectionDz m₀) + wallDiskCurvature (wallHermitianConnectionDz m₁)) /
      (2 * (Real.pi : ℂ) * Complex.I) = (wallLineBundleDegree ℂ E : ℂ) := by
  rw [wallHermitianConnection_curvature_eq_transitionPeriod E h₀ h₁ hP₀ hP₁ hMetric,
    wallTransitionPeriod, integral_wallLineBundle_transition_degree E zero_lt_one]
  have hPi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hPi, Complex.I_ne_zero] <;> ring

end

end Uniruledness.AbelianCover

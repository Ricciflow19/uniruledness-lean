import Uniruledness.AbelianCover.ComplexDiskAreaIntegral
import Uniruledness.AbelianCover.RealCovectorComplexCoefficient
import Uniruledness.AbelianCover.WallClutchingStokes

/-!
# Globally exact forms have zero area pairing on a wall sphere
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap MeasureTheory Metric Set
open scoped ContDiff Interval

noncomputable section

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real Stokes formula on a complex unit disk, expressed through
the complex coefficient of the real one-form. -/
theorem realCovector_unitDisk_integral_extDeriv_eq_circleIntegral_re
    (θ : ℂ → ℂ →L[ℝ] ℝ) (hθ : ContDiff ℝ 1 θ) :
    (∫ z in ball (0 : ℂ) 1, extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ 0 (θ w)) z ![1, Complex.I]) =
      (∮ z in C((0 : ℂ), 1), realCovectorComplexCoefficient (θ z)).re := by
  let a := realCovectorComplexCoefficient ∘ θ
  let D (z : ℂ) := complexFormExteriorDerivative (fderiv ℝ a z)
  have ha : ContDiff ℝ 1 a := realCovectorComplexCoefficient.contDiff.comp hθ
  have hA : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  have hD : Continuous D := ((hA.clm_apply continuous_const).const_mul Complex.I).sub
    (hA.clm_apply continuous_const)
  have hCoeff (z : ℂ) : (D z).re = extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ 0 (θ w)) z ![1, Complex.I] :=
    realCovectorComplexCoefficient_extDeriv (hθ.differentiable (by decide) z)
  have hρ : Continuous (fun z => extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ 0 (θ w)) z ![1, Complex.I]) := by
    simp_rw [← hCoeff]
    exact Complex.continuous_re.comp hD
  let K (r t : ℝ) := (r : ℂ) * D (circleMap 0 r t)
  have hCircle : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hK : Continuous (Function.uncurry K) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (hD.comp hCircle)
  have hStokes := circleIntegral_disk_stokes a ha (show (0 : ℝ) ≤ 1 by norm_num)
  change (∮ z in C((0 : ℂ), 1), a z) = ∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi, K r t at hStokes
  change _ = (∮ z in C((0 : ℂ), 1), a z).re
  rw [integral_unitDisk_eq_polar _ hρ, hStokes]
  have hReal := continuousLinearMap_iterated_intervalIntegral_comp Complex.reCLM K hK 0 1 0 (2 * Real.pi)
  change (∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi, K r t).re =
    ∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi, (K r t).re at hReal
  rw [hReal]
  apply intervalIntegral.integral_congr
  intro r _
  apply intervalIntegral.integral_congr
  intro t _
  change _ = ((r : ℂ) * D (circleMap 0 r t)).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hCoeff]

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If two real one-forms agree under the inversion transition on the
gluing circle, their exterior derivatives have zero summed disk integral. -/
theorem wall_unitDisks_integral_extDeriv_sum_eq_zero {θ₀ θ₁ : ℂ → ℂ →L[ℝ] ℝ}
    (h₀ : ContDiff ℝ 1 θ₀) (h₁ : ContDiff ℝ 1 θ₁)
    (hGlue : ∀ z ∈ sphere (0 : ℂ) 1,
      θ₀ z = (θ₁ z⁻¹).comp (fderiv ℝ (fun w : ℂ => w⁻¹) z)) :
    (∫ z in ball (0 : ℂ) 1, extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ 0 (θ₀ w)) z ![1, Complex.I]) +
      (∫ z in ball (0 : ℂ) 1, extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ 0 (θ₁ w)) z ![1, Complex.I]) = 0 := by
  let a₀ := realCovectorComplexCoefficient ∘ θ₀
  let a₁ := realCovectorComplexCoefficient ∘ θ₁
  have ha₀ : ContDiff ℝ 1 a₀ := realCovectorComplexCoefficient.contDiff.comp h₀
  have ha₁ : ContDiff ℝ 1 a₁ := realCovectorComplexCoefficient.contDiff.comp h₁
  have hCircle : EqOn (fun z => a₀ z + z⁻¹ ^ 2 * a₁ z⁻¹) (fun _ => (0 : ℂ)) (sphere 0 1) := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      rintro rfl
      simpa using hz
    let L := ContinuousLinearMap.toSpanSingleton ℂ (-(z ^ 2)⁻¹)
    have hInv : fderiv ℝ (fun w : ℂ => w⁻¹) z = L.restrictScalars ℝ :=
      ((hasFDerivAt_inv hz₀).restrictScalars ℝ).fderiv
    change realCovectorComplexCoefficient (θ₀ z) + z⁻¹ ^ 2 * realCovectorComplexCoefficient (θ₁ z⁻¹) = 0
    rw [hGlue z hz, hInv, realCovectorComplexCoefficient_comp]
    change realCovectorComplexCoefficient (θ₁ z⁻¹) * (1 * (-(z ^ 2)⁻¹)) +
      z⁻¹ ^ 2 * realCovectorComplexCoefficient (θ₁ z⁻¹) = 0
    rw [one_mul, inv_pow]
    ring
  have hSum := circleClutching_curvature_disk_sum_eq_period ha₀ ha₁ hCircle
  rw [← circleIntegral_disk_stokes a₀ ha₀ (show (0 : ℝ) ≤ 1 by norm_num),
    ← circleIntegral_disk_stokes a₁ ha₁ (show (0 : ℝ) ≤ 1 by norm_num)] at hSum
  rw [realCovector_unitDisk_integral_extDeriv_eq_circleIntegral_re θ₀ h₀,
    realCovector_unitDisk_integral_extDeriv_eq_circleIntegral_re θ₁ h₁, ← Complex.add_re]
  change ((∮ z in C((0 : ℂ), 1), a₀ z) + (∮ z in C((0 : ℂ), 1), a₁ z)).re = 0
  rw [hSum]
  simp [circleIntegral]

end

end Uniruledness.AbelianCover

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Uniruledness.AbelianCover.PlaneDolbeaultPolarDifferential

/-!
# Cauchy–Green identity for a compactly supported smooth function
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev polar (r θ : ℝ) := Complex.polarCoord.symm (r, θ)

private def radial (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  fderiv ℝ f (polar p.1 p.2) (planePolarPhase p.2)

private def angular (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  I * fderiv ℝ f (polar p.1 p.2) (I * planePolarPhase p.2)

private theorem continuous_polar : Continuous (fun p : ℝ × ℝ => polar p.1 p.2) := by
  simp only [polar, Complex.polarCoord_symm_apply]
  fun_prop

private theorem continuous_phase : Continuous planePolarPhase := by
  unfold planePolarPhase
  fun_prop

private theorem continuous_radial {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (radial f) :=
  ((hf.continuous_fderiv one_ne_zero).comp continuous_polar).clm_apply
    (continuous_phase.comp continuous_snd)

private theorem continuous_angular {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (angular f) :=
  continuous_const.mul (((hf.continuous_fderiv one_ne_zero).comp continuous_polar).clm_apply
    (continuous_const.mul (continuous_phase.comp continuous_snd)))

private theorem radial_integral {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (R θ : ℝ) (hR : 0 < R)
    (hOuter : f (polar R θ) = 0) :
    (∫ r in Ioo (0 : ℝ) R, radial f (r, θ)) = -f 0 := by
  have hD (r : ℝ) : HasDerivAt (fun s => f (polar s θ)) (radial f (r, θ)) r :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_planePolar_radius r θ))
  have hC : Continuous (fun r => radial f (r, θ)) :=
    (continuous_radial hf).comp (continuous_id.prodMk continuous_const)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hD r) (hC.intervalIntegrable _ _),
    hOuter, show polar 0 θ = 0 by simp [polar, Complex.polarCoord_symm_apply], zero_sub]

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem angular_integral {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ) (hr : 0 < r) :
    (∫ θ in Ioo (-Real.pi) Real.pi, angular f (r, θ)) = 0 := by
  let D (θ : ℝ) := fderiv ℝ f (polar r θ) (I * polar r θ)
  have hD (θ : ℝ) : HasDerivAt (fun s => f (polar r s)) (D θ) θ :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_planePolar_angle r θ))
  have hC : Continuous D := by
    have hZ := continuous_polar.comp ((continuous_const : Continuous (fun _ : ℝ => r)).prodMk continuous_id)
    exact ((hf.continuous_fderiv one_ne_zero).comp hZ).clm_apply (continuous_const.mul hZ)
  have hEnd : polar r Real.pi = polar r (-Real.pi) := by
    simp [polar, Complex.polarCoord_symm_apply, Real.sin_neg, Real.cos_neg]
  have hFTC : (∫ θ in Ioo (-Real.pi) Real.pi, D θ) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ) (hC.intervalIntegrable _ _),
      hEnd, sub_self]
  have hIntegrand (θ : ℝ) : angular f (r, θ) = (I / (r : ℂ)) * D θ := by
    let e := planePolarPhase θ
    have hZ : I * polar r θ = r • (I * e) := by
      rw [polar, planePolar_eq, real_smul]
      ring
    change I * fderiv ℝ f (polar r θ) (I * e) =
      (I / (r : ℂ)) * fderiv ℝ f (polar r θ) (I * polar r θ)
    rw [hZ, map_smul, real_smul]
    field_simp [show (r : ℂ) ≠ 0 from ofReal_ne_zero.mpr hr.ne']
  simp_rw [hIntegrand, integral_const_mul, hFTC, mul_zero]

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The plane Cauchy kernel paired with the unscaled Dolbeault
derivative of a compactly supported function recovers its value at
the origin. -/
theorem planeCauchyGreenIdentity {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (R₀ : ℝ) (hSupp : ∀ z : ℂ, R₀ < ‖z‖ → f z = 0) :
    (∫ z : ℂ, z⁻¹ * antiHolomorphicFunctionDifferential f 1 z) =
      -((2 * Real.pi : ℝ) : ℂ) * f 0 := by
  let R := max R₀ 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right R₀ (0 : ℝ)]
  have hR₀ : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ (0 : ℝ)]
  let A := Ioo (0 : ℝ) R
  let B := Ioo (-Real.pi) Real.pi
  let S := A ×ˢ B
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  let G (p : ℝ × ℝ) := p.1 • ((polar p.1 p.2)⁻¹ * antiHolomorphicFunctionDifferential f 1 (polar p.1 p.2))
  have hZero (z : ℂ) (hz : R₀ < ‖z‖) : fderiv ℝ f z = 0 := by
    have hEq : f =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).eventually_mem hz] with w hw
      exact hSupp w hw
    rw [hEq.fderiv_eq]
    change fderiv ℝ (0 : ℂ → ℂ) z = 0
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) z).fderiv
  have hPol (p : ℝ × ℝ) (hp : p ∈ Complex.polarCoord.target) :
      G p = S.indicator (fun q => radial f q + angular f q) p := by
    have hp₁ : 0 < p.1 := hp.1
    have hp₂ : p.2 ∈ B := hp.2
    by_cases h : p.1 < R
    · have hpS : p ∈ S := ⟨⟨hp₁, h⟩, hp₂⟩
      have hFun := planeDolbeaultCauchyKernel_polar hp₁ (hf.differentiable one_ne_zero (polar p.1 p.2))
      have hrD : deriv (fun r => f (polar r p.2)) p.1 = radial f p :=
        ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt p.1
          (hasDerivAt_planePolar_radius p.1 p.2)).deriv
      have hθD : deriv (fun θ => f (polar p.1 θ)) p.2 =
          fderiv ℝ f (polar p.1 p.2) (I * polar p.1 p.2) :=
        ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt p.2
          (hasDerivAt_planePolar_angle p.1 p.2)).deriv
      rw [indicator_of_mem hpS]
      change (p.1 : ℂ) * ((polar p.1 p.2)⁻¹ * antiHolomorphicFunctionDifferential f 1 (polar p.1 p.2)) = _
      rw [← mul_assoc, hFun, hrD, hθD]
      have hZ : I * polar p.1 p.2 = p.1 • (I * planePolarPhase p.2) := by
        rw [polar, planePolar_eq, real_smul]
        ring
      rw [hZ, map_smul, real_smul]
      unfold angular
      field_simp [show (p.1 : ℂ) ≠ 0 from ofReal_ne_zero.mpr hp₁.ne']
    · have hZ : R₀ < ‖polar p.1 p.2‖ := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp₁]
        exact hR₀.trans_le (le_of_not_gt h)
      rw [indicator_of_notMem (show p ∉ S from fun hx => h hx.1.2)]
      simp only [G, antiHolomorphicFunctionDifferential, hZero _ hZ,
        zero_apply, mul_zero, add_zero, smul_zero]
  have hSub : S ⊆ Complex.polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  have hAInt : IntegrableOn (radial f) S :=
    ((continuous_radial hf).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hBInt : IntegrableOn (angular f) S :=
    ((continuous_angular hf).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hA (θ : ℝ) : (∫ r in A, radial f (r, θ)) = -f 0 := by
    apply radial_integral hf R θ hR
    apply hSupp
    rw [Complex.norm_polarCoord_symm, abs_of_pos hR]
    exact hR₀
  rw [← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Complex.polarCoord.target, G p) = _
  rw [setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hPol,
    setIntegral_indicator hS, inter_eq_right.mpr hSub, integral_add hAInt hBInt]
  have hFirst : (∫ p in S, radial f p) = -((2 * Real.pi : ℝ) : ℂ) * f 0 := by
    change (∫ p in A ×ˢ B, radial f p ∂(volume.prod volume)) = _
    rw [← setIntegral_prod_swap A B]
    have hs : IntegrableOn (fun p : ℝ × ℝ => radial f p.swap) (B ×ˢ A) (volume.prod volume) :=
      ((continuous_radial hf).comp continuous_swap).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [setIntegral_prod (fun p : ℝ × ℝ => radial f p.swap) hs]
    simp_rw [Prod.swap_prod_mk, hA]
    rw [setIntegral_const]
    have hVol : (volume : Measure ℝ).real B = 2 * Real.pi := by
      change (volume (Ioo (-Real.pi) Real.pi)).toReal = _
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [hVol, real_smul]
    ring
  have hSecond : (∫ p in S, angular f p) = 0 := by
    change (∫ p in A ×ˢ B, angular f p ∂(volume.prod volume)) = 0
    rw [setIntegral_prod (angular f) (show IntegrableOn (angular f) (A ×ˢ B) (volume.prod volume) from hBInt)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    exact angular_integral hf r hr.1
  rw [hFirst, hSecond, add_zero]

end

end Uniruledness.AbelianCover

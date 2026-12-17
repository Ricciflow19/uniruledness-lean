import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Uniruledness.AbelianCover.ComplexAnnulusStokes
import Uniruledness.AbelianCover.ComplexHermitianConnection

/-!
# Real and complex curvature coefficients in a complex disk
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory
open scoped ContDiff Interval

noncomputable section

private def complexPotentialDzLinear : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  (1 / 2 : ℝ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ Complex.I))

private theorem complexPotentialDzLinear_apply (L : ℂ →L[ℝ] ℝ) :
    complexPotentialDzLinear L = ((L 1 : ℂ) - Complex.I * (L Complex.I : ℂ)) / 2 := by
  simp only [complexPotentialDzLinear, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    _root_.smul_apply, _root_.sub_apply, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, smul_eq_mul]
  ring

private theorem complexPotentialDz_eq_comp (f : ℂ → ℝ) :
    complexPotentialDz f = complexPotentialDzLinear ∘ fderiv ℝ f := by
  funext x
  exact (complexPotentialDzLinear_apply (fderiv ℝ f x)).symm

/-- A twice continuously differentiable potential gives a continuously
differentiable coefficient of its complex differential. -/
theorem complexPotentialDz_contDiff {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (complexPotentialDz f) := by
  rw [complexPotentialDz_eq_comp]
  exact complexPotentialDzLinear.contDiff.comp (hf.fderiv_right (by norm_num))

/-- The imaginary curvature coefficient of the negative Chern
connection is minus one half of the real conjugate-potential curvature. -/
theorem complexPotentialDz_negative_curvature_im {f : ℂ → ℝ} {x : ℂ}
    (hf : ContDiffAt ℝ 2 f x) :
    (complexFormExteriorDerivative (fderiv ℝ (fun y => -complexPotentialDz f y) x)).im =
      -(1 / 2 : ℝ) * extDeriv (complexPotentialOneForm f) x ![(1 : ℂ), Complex.I] := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have h := (complexPotentialDzLinear.hasFDerivAt.comp x
    ((contDiffAt_fderiv_complexPotential hf).differentiableAt_one.hasFDerivAt)).neg
  have hD : HasFDerivAt (fun y => -complexPotentialDz f y) (-(complexPotentialDzLinear.comp H)) x := by
    rw [complexPotentialDz_eq_comp]
    exact h
  rw [hD.fderiv, complexFormExteriorDerivative, extDeriv_complexPotentialOneForm_apply hf]
  change (Complex.I * (-(complexPotentialDzLinear.comp H)) 1 -
    (-(complexPotentialDzLinear.comp H)) Complex.I).im =
      -(1 / 2 : ℝ) * (H Complex.I (Complex.I • (1 : ℂ)) - H 1 (Complex.I • Complex.I))
  simp [ContinuousLinearMap.comp_apply, complexPotentialDzLinear_apply,
    smul_eq_mul, Complex.mul_im, Complex.mul_re, Complex.div_ofNat_im, Complex.div_ofNat_re]
  ring

/-- The real conjugate-potential curvature integral over the unit disk
in polar coordinates. -/
def realPotentialDiskCurvature (f : ℂ → ℝ) : ℝ :=
  ∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
    r * extDeriv (complexPotentialOneForm f) (circleMap 0 r t) ![(1 : ℂ), Complex.I]

/-- A continuous real-linear map commutes with the iterated integral of
a continuous complex kernel over two compact real intervals. -/
theorem continuousLinearMap_iterated_intervalIntegral_comp (L : ℂ →L[ℝ] ℝ) (K : ℝ → ℝ → ℂ)
    (hK : Continuous (Function.uncurry K)) (a b c d : ℝ) :
    L (∫ r in a..b, ∫ t in c..d, K r t) = ∫ r in a..b, ∫ t in c..d, L (K r t) := by
  have hI : Continuous (fun r => ∫ t in c..d, K r t) :=
    contDiff_zero.mp ((contDiff_zero.mpr hK).parametric_intervalIntegral)
  have hOuter : L (∫ r in a..b, ∫ t in c..d, K r t) = ∫ r in a..b, L (∫ t in c..d, K r t) :=
    (L.intervalIntegral_comp_comm (hI.intervalIntegrable a b)).symm
  rw [hOuter]
  apply intervalIntegral.integral_congr
  intro r _
  have hKr : Continuous (K r) := hK.comp (continuous_const.prodMk continuous_id)
  exact (L.intervalIntegral_comp_comm (hKr.intervalIntegrable c d)).symm

set_option maxHeartbeats 1200000 in
/-- The imaginary part of the complex connection curvature integral
is minus half the real conjugate-potential curvature integral. -/
theorem complexPotentialDz_negative_diskCurvature_im {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
        (r : ℂ) * complexFormExteriorDerivative
          (fderiv ℝ (fun y => -complexPotentialDz f y) (circleMap 0 r t))).im =
      -(1 / 2 : ℝ) * realPotentialDiskCurvature f := by
  let a (y : ℂ) := -complexPotentialDz f y
  have ha : ContDiff ℝ 1 a := (complexPotentialDz_contDiff hf).neg
  have hD : Continuous (fderiv ℝ a) := ha.continuous_fderiv one_ne_zero
  let K (r t : ℝ) := (r : ℂ) * complexFormExteriorDerivative (fderiv ℝ a (circleMap 0 r t))
  have hCurve : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hCoeff : Continuous (fun z => complexFormExteriorDerivative (fderiv ℝ a z)) :=
    ((hD.clm_apply continuous_const).const_mul Complex.I).sub (hD.clm_apply continuous_const)
  have hK : Continuous (Function.uncurry K) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (hCoeff.comp hCurve)
  change (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, K r t).im = _
  have hIm := continuousLinearMap_iterated_intervalIntegral_comp Complex.imCLM K hK 0 1 0 (2 * Real.pi)
  change (∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, K r t).im =
    ∫ r in (0 : ℝ)..1, ∫ t in (0 : ℝ)..2 * Real.pi, (K r t).im at hIm
  rw [hIm, realPotentialDiskCurvature, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [K, a]
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    complexPotentialDz_negative_curvature_im hf.contDiffAt]
  ring

end

end Uniruledness.AbelianCover

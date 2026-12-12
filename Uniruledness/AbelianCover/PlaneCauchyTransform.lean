import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Uniruledness.AbelianCover.CauchyKernelLocalIntegrability
import Uniruledness.AbelianCover.PlaneCauchyGreenIdentity

/-!
# Solving the plane Dolbeault equation with the Cauchy transform
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory Metric Set
open scoped ContDiff Convolution

noncomputable section

private abbrev kernel (z : ℂ) := z⁻¹
private abbrev multiplication := ContinuousLinearMap.mul ℝ ℂ

/-- The Cauchy transform for the unscaled antiholomorphic derivative. -/
def planeCauchyTransform (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (kernel ⋆[multiplication] f) x

/-- Compactly supported smooth data yield a Cauchy transform of the
same differentiability class. -/
theorem planeCauchyTransform_contDiff {n : ℕ∞} {f : ℂ → ℂ}
    (hf : ContDiff ℝ n f) (hSupp : HasCompactSupport f) :
    ContDiff ℝ n (planeCauchyTransform f) :=
  contDiff_const.mul (hSupp.contDiff_convolution_right multiplication complexInv_locallyIntegrable hf)

private theorem reflected_sub_fderiv {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (x z v : ℂ) :
    fderiv ℝ (fun w : ℂ => f (x - w)) z v = -fderiv ℝ f (x - z) v := by
  let L := fderiv ℝ f (x - z)
  have h : HasFDerivAt (fun w : ℂ => f (x - w)) (L.comp (-ContinuousLinearMap.id ℝ ℂ)) z :=
    (hf.differentiable one_ne_zero _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
  rw [h.fderiv]
  change L (-v) = -L v
  exact L.map_neg v

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cauchy transform solves the antiholomorphic equation for a
compactly supported once continuously differentiable datum. -/
theorem antiHolomorphicFunctionDifferential_planeCauchyTransform
    {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hSupp : HasCompactSupport f) (x : ℂ) :
    antiHolomorphicFunctionDifferential (planeCauchyTransform f) 1 x = f x := by
  let c := ((2 * Real.pi : ℝ) : ℂ)
  have hc : c ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  let q (z : ℂ) := f (x - z)
  have hq : ContDiff ℝ 1 q := hf.comp (contDiff_const.sub contDiff_id)
  obtain ⟨R₀, hR₀⟩ := hSupp.isCompact.isBounded.subset_ball (0 : ℂ)
  have hqSupp (z : ℂ) (hz : R₀ + ‖x‖ < ‖z‖) : q z = 0 := by
    by_contra hn
    have hBall : x - z ∈ ball (0 : ℂ) R₀ := hR₀ (subset_tsupport _ hn)
    have hBound := (mem_ball_zero_iff.mp hBall)
    have hTriangle : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le x (x - z)
    linarith
  have hGreen := planeCauchyGreenIdentity hq (R₀ + ‖x‖) hqSupp
  have hAnti (z : ℂ) :
      antiHolomorphicFunctionDifferential q 1 z = -antiHolomorphicFunctionDifferential f 1 (x - z) := by
    simp only [antiHolomorphicFunctionDifferential, q, reflected_sub_fderiv hf, mul_neg]
    ring
  have hKernelIntegral :
      (∫ z : ℂ, kernel z * antiHolomorphicFunctionDifferential f 1 (x - z)) = c * f x := by
    simp_rw [hAnti, mul_neg, integral_neg] at hGreen
    simpa only [q, sub_zero, neg_mul, neg_inj] using hGreen
  let Z := kernel ⋆[multiplication] f
  have hD := hSupp.hasFDerivAt_convolution_right multiplication complexInv_locallyIntegrable hf x
  have hEvaluation (v : ℂ) :
      fderiv ℝ Z x v = ∫ z : ℂ, kernel z * fderiv ℝ f (x - z) v := by
    rw [hD.fderiv, convolution_precompR_apply multiplication complexInv_locallyIntegrable
      (hSupp.fderiv ℝ) (hf.continuous_fderiv one_ne_zero), convolution_def]
    rfl
  have hInt (v : ℂ) : Integrable (fun z : ℂ => kernel z * fderiv ℝ f (x - z) v) volume := by
    have hCv : Continuous (fun z : ℂ => fderiv ℝ f z v) :=
      (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hv := (hSupp.fderiv ℝ).comp_left (g := fun L => L v) rfl
    exact hv.convolutionExists_right multiplication complexInv_locallyIntegrable hCv x
  have hZ : antiHolomorphicFunctionDifferential Z 1 x = c * f x := by
    unfold antiHolomorphicFunctionDifferential
    rw [hEvaluation 1, hEvaluation (I • (1 : ℂ)), ← integral_const_mul,
      ← integral_add (hInt 1) ((hInt (I • (1 : ℂ))).const_mul I), ← hKernelIntegral]
    apply integral_congr_ae
    filter_upwards with z
    unfold antiHolomorphicFunctionDifferential
    ring
  have hScale (v : ℂ) : fderiv ℝ (planeCauchyTransform f) x v = c⁻¹ * fderiv ℝ Z x v := by
    have h := (hD.differentiableAt.hasFDerivAt.const_smul c⁻¹).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h
  calc
    antiHolomorphicFunctionDifferential (planeCauchyTransform f) 1 x =
        c⁻¹ * antiHolomorphicFunctionDifferential Z 1 x := by
      unfold antiHolomorphicFunctionDifferential
      rw [hScale, hScale]
      ring
    _ = f x := by rw [hZ, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.ComplexAnnulusStokes
import Uniruledness.AbelianCover.RectangleOneFormStokes

/-!
# Stokes on a complex disk in regular polar coordinates
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory
open scoped Interval

noncomputable section

private abbrev u (t : ℝ) := circleMap 0 1 t
private abbrev z (r t : ℝ) := circleMap 0 r t

private theorem polar_radius_derivative (r t : ℝ) :
    HasDerivAt (fun s => z s t) (u t) r := by
  have h : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 r := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := r)).hasDerivAt
  simpa [circleMap] using h.mul_const (Complex.exp ((t : ℂ) * Complex.I))

private theorem polar_unit_mul_star (t : ℝ) : u t * star (u t) = 1 := by
  have hNorm : ‖u t‖ = 1 := by simp [norm_circleMap_zero]
  have h : u t * star (u t) = (Complex.normSq (u t) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.normSq] <;> ring
  rw [h, Complex.normSq_eq_norm_sq, hNorm, one_pow, Complex.ofReal_one]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Stokes for a continuously differentiable complex one-form on
the disk of radius `R`. The polar density is the exterior derivative
coefficient times the radius, with no contribution at radius zero. -/
theorem circleIntegral_disk_stokes (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 ≤ R) :
    (∮ w in C((0 : ℂ), R), f w) =
      ∫ r : ℝ in 0..R, ∫ t : ℝ in 0..2 * Real.pi,
        (r : ℂ) * complexFormExteriorDerivative (fderiv ℝ f (z r t)) := by
  let L := fderiv ℝ f
  let A (r t : ℝ) := u t * f (z r t)
  let B (r t : ℝ) := (z r t * Complex.I) * f (z r t)
  let dA (r t : ℝ) := (u t * Complex.I) * f (z r t) + u t * L (z r t) (z r t * Complex.I)
  let dB (r t : ℝ) := (u t * Complex.I) * f (z r t) + (z r t * Complex.I) * L (z r t) (u t)
  have hF : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hDA (r t : ℝ) : HasDerivAt (A r) (dA r t) t := by
    have h := ((hF (z r t)).hasFDerivAt.comp t (hasDerivAt_circleMap 0 r t).hasFDerivAt).hasDerivAt
    have h' : HasDerivAt (fun v => f (z r v)) (L (z r t) (z r t * Complex.I)) t := by
      simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
    exact (hasDerivAt_circleMap 0 1 t).mul h'
  have hDB (r t : ℝ) : HasDerivAt (fun v => B v t) (dB r t) r := by
    have h := ((hF (z r t)).hasFDerivAt.comp r (polar_radius_derivative r t).hasFDerivAt).hasDerivAt
    have h' : HasDerivAt (fun v => f (z v t)) (L (z r t) (u t)) r := by
      simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h
    exact ((polar_radius_derivative r t).mul_const Complex.I).mul h'
  have hLC : Continuous L := hf.continuous_fderiv (by norm_num)
  have hFC : Continuous f := hF.continuous
  have hUC : Continuous (fun t : ℝ => u t) := by unfold u circleMap; fun_prop
  have hZC : Continuous (fun p : ℝ × ℝ => z p.1 p.2) := by unfold z circleMap; fun_prop
  have hDAC : Continuous (Function.uncurry dA) := by
    unfold Function.uncurry dA
    fun_prop
  have hDBC : Continuous (Function.uncurry dB) := by
    unfold Function.uncurry dB
    fun_prop
  have hDensity (r t : ℝ) : dB r t - dA r t = (r : ℂ) * complexFormExteriorDerivative (L (z r t)) := by
    have hZ : z r t = (r : ℂ) * u t := by simp [circleMap]
    have hL : L (z r t) (z r t * Complex.I) =
        (r : ℂ) * L (z r t) (u t * Complex.I) := by
      have h := congrArg (fun w : ℂ => w * Complex.I) hZ
      simp only [mul_assoc] at h
      rw [h]
      simpa only [Complex.real_smul] using (L (z r t)).map_smul r (u t * Complex.I)
    have hZI : z r t * Complex.I = (r : ℂ) * u t * Complex.I := by rw [hZ]
    unfold dA dB
    rw [hL]
    calc
      _ = (r : ℂ) * u t * (Complex.I * L (z r t) (u t) - L (z r t) (u t * Complex.I)) := by
        rw [hZI]
        ring
      _ = _ := by
        rw [complexFormExteriorDerivative_rotate, mul_assoc, ← mul_assoc (u t), polar_unit_mul_star, one_mul]
  have hStokes := rectangleOneForm_stokes A B dA dB hR
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hDA hDB hDAC hDBC
  have hAper (r : ℝ) : A r (2 * Real.pi) = A r 0 := by
    unfold A u z circleMap
    simp [Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  have hB0 (t : ℝ) : B 0 t = 0 := by simp [B, circleMap]
  have hCircle : (∮ w in C((0 : ℂ), R), f w) = ∫ t : ℝ in 0..2 * Real.pi, B R t := by
    rw [circleIntegral]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [deriv_circleMap, smul_eq_mul, B]
  rw [hCircle]
  simpa only [hDensity, hAper, hB0, sub_zero, sub_self, intervalIntegral.integral_zero] using hStokes.symm

end

end Uniruledness.AbelianCover

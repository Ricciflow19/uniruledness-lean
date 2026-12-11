import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.LinearCombination

/-!
# Stokes on a complex annulus via the logarithmic rectangle
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory
open scoped Interval

noncomputable section

/-- The exterior derivative coefficient for the complex one-form (f(z)\,dz). -/
def complexFormExteriorDerivative (L : ℂ →L[ℝ] ℂ) : ℂ :=
  Complex.I * L 1 - L Complex.I

private theorem complexFormExteriorDerivative_rotate (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    Complex.I * L w - L (w * Complex.I) = star w * complexFormExteriorDerivative L := by
  have hW : w.re • (1 : ℂ) + w.im • Complex.I = w := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im w
  have hWI : w.re • Complex.I - w.im • (1 : ℂ) = w * Complex.I := calc
    _ = (w.re • (1 : ℂ) + w.im • Complex.I) * Complex.I := by
      simp only [Complex.real_smul, mul_one, add_mul, mul_assoc, Complex.I_mul_I, mul_neg, sub_eq_add_neg]
    _ = _ := congrArg (· * Complex.I) hW
  have hL : L w = (w.re : ℂ) * L 1 + (w.im : ℂ) * L Complex.I := calc
    _ = L (w.re • (1 : ℂ) + w.im • Complex.I) := congrArg L hW.symm
    _ = w.re • L 1 + w.im • L Complex.I := by rw [map_add, map_smul, map_smul]
    _ = _ := by simp only [Complex.real_smul]
  have hLI : L (w * Complex.I) = (w.re : ℂ) * L Complex.I - (w.im : ℂ) * L 1 := calc
    _ = L (w.re • Complex.I - w.im • (1 : ℂ)) := congrArg L hWI.symm
    _ = w.re • L Complex.I - w.im • L 1 := by rw [map_sub, map_smul, map_smul]
    _ = _ := by simp only [Complex.real_smul]
  have hStar : star w = (w.re : ℂ) - (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hL, hLI, hStar, complexFormExteriorDerivative]
  linear_combination (w.im : ℂ) * L 1 * Complex.I_sq

private def annulusExpDifferential (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (((1 : ℂ →L[ℂ] ℂ).smulRight (Complex.exp z))).restrictScalars ℝ

private theorem annulusExpDifferential_apply (z w : ℂ) :
    annulusExpDifferential z w = w * Complex.exp z := rfl

private def annulusPullback (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp z * f (Complex.exp z)

private def annulusPullbackDifferential (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.exp z • ((fderiv ℝ f (Complex.exp z)).comp (annulusExpDifferential z)) +
    f (Complex.exp z) • annulusExpDifferential z

private theorem annulusPullback_hasFDerivAt {f : ℂ → ℂ} (hf : Differentiable ℝ f) (z : ℂ) :
    HasFDerivAt (annulusPullback f) (annulusPullbackDifferential f z) z := by
  have e : HasFDerivAt Complex.exp (annulusExpDifferential z) z :=
    (Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ
  exact e.mul ((hf (Complex.exp z)).hasFDerivAt.comp z e)

private theorem annulusPullback_exteriorDerivative (f : ℂ → ℂ) (z : ℂ) :
    complexFormExteriorDerivative (annulusPullbackDifferential f z) =
      (Complex.exp z * star (Complex.exp z)) *
        complexFormExteriorDerivative (fderiv ℝ f (Complex.exp z)) := by
  let w := Complex.exp z
  let L := fderiv ℝ f w
  change Complex.I * annulusPullbackDifferential f z 1 -
    annulusPullbackDifferential f z Complex.I = (w * star w) * complexFormExteriorDerivative L
  simp only [annulusPullbackDifferential, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, annulusExpDifferential_apply, one_mul, smul_eq_mul]
  change Complex.I * (w * L w + f w * w) - (w * L (Complex.I * w) + f w * (Complex.I * w)) =
    (w * star w) * complexFormExteriorDerivative L
  have hm : L (Complex.I * w) = L (w * Complex.I) := congrArg L (mul_comm _ _)
  rw [hm]
  calc
    _ = w * (Complex.I * L w - L (w * Complex.I)) := by ring
    _ = _ := by rw [complexFormExteriorDerivative_rotate, mul_assoc]

private theorem circleIntegral_annulusPullback (f : ℂ → ℂ) (a : ℝ) :
    (∮ z in C((0 : ℂ), Real.exp a), f z) =
      Complex.I * ∫ t : ℝ in 0..2 * Real.pi, annulusPullback f ((a : ℂ) + (t : ℂ) * Complex.I) := by
  rw [circleIntegral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [deriv_circleMap, circleMap, zero_add, smul_eq_mul, annulusPullback, Complex.ofReal_exp,
    ← Complex.exp_add]
  ring

set_option maxHeartbeats 6700000 in
/-- The difference of the two boundary integrals of a differentiable
complex one-form is its exterior derivative integrated in logarithmic
coordinates, with the exact area factor (|e^z|^2). -/
theorem circleIntegral_annulus_stokes (f : ℂ → ℂ) (hf : Differentiable ℝ f) (a b : ℝ)
    (hInt : IntegrableOn (fun z : ℂ =>
      (Complex.exp z * star (Complex.exp z)) * complexFormExteriorDerivative (fderiv ℝ f (Complex.exp z)))
      ([[a, b]] ×ℂ [[0, 2 * Real.pi]])) :
    (∮ z in C((0 : ℂ), Real.exp b), f z) - (∮ z in C((0 : ℂ), Real.exp a), f z) =
      ∫ x : ℝ in a..b, ∫ y : ℝ in 0..2 * Real.pi,
        let w := Complex.exp ((x : ℂ) + (y : ℂ) * Complex.I)
        (w * star w) * complexFormExteriorDerivative (fderiv ℝ f w) := by
  let F := annulusPullback f
  let D := annulusPullbackDifferential f
  have hCont : Continuous F := Complex.continuous_exp.mul (hf.continuous.comp Complex.continuous_exp)
  have hDensity (z : ℂ) : Complex.I * D z 1 - D z Complex.I =
      (Complex.exp z * star (Complex.exp z)) * complexFormExteriorDerivative (fderiv ℝ f (Complex.exp z)) :=
    annulusPullback_exteriorDerivative f z
  have hI : IntegrableOn (fun z => Complex.I • D z 1 - D z Complex.I) ([[a, b]] ×ℂ [[0, 2 * Real.pi]]) := by
    change IntegrableOn (fun z => Complex.I * D z 1 - D z Complex.I) _
    simpa only [hDensity] using hInt
  have hRect := Complex.integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real F D
    ⟨a, 0⟩ ⟨b, 2 * Real.pi⟩ hCont.continuousOn
    (fun z _ => annulusPullback_hasFDerivAt hf z) hI
  have hPeriod (x : ℝ) : F ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = F x := by
    unfold F annulusPullback
    have h : Complex.exp ((x : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp (x : ℂ) := by
      push_cast
      exact Complex.exp_periodic _
    rw [h]
  rw [circleIntegral_annulusPullback f b, circleIntegral_annulusPullback f a]
  simpa only [Complex.re, Complex.im, Complex.ofReal_zero, zero_mul, add_zero,
    hPeriod, sub_self, zero_add, smul_eq_mul, hDensity, F] using hRect

end

end Uniruledness.AbelianCover

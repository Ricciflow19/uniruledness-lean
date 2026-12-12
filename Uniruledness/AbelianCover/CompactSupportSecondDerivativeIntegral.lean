import Uniruledness.AbelianCover.CompactSupportCoordinateStokes

/-!
# Moving two directional derivatives onto a compactly supported test
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsAddHaarMeasure μ]

private theorem contDiff_directionalDerivative {n : ℕ∞ω} {f : E → ℝ}
    (hf : ContDiff ℝ (n + 1) f) (v : E) : ContDiff ℝ n (fun x => fderiv ℝ f x v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right le_rfl)

private theorem integral_test_mul_derivative {ψ f : E → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport ψ) (v : E) :
    ∫ x, ψ x * fderiv ℝ f x v ∂μ = - ∫ x, fderiv ℝ ψ x v * f x ∂μ := by
  have hψ' : Continuous (fun x => fderiv ℝ ψ x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hψ.continuous_fderiv (by norm_num))
  have hf' : Continuous (fun x => fderiv ℝ f x v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hf.continuous_fderiv (by norm_num))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hψ'.mul hf.continuous).integrable_of_hasCompactSupport (hs.fderiv_apply ℝ v).mul_right)
    ((hψ.continuous.mul hf').integrable_of_hasCompactSupport hs.mul_right)
    ((hψ.continuous.mul hf.continuous).integrable_of_hasCompactSupport hs.mul_right)
    (fun x _ => hψ.differentiable (by norm_num) x)
    (fun x _ => hf.differentiable (by norm_num) x)

/-- Twice integrating by parts transfers the two derivatives from the
smooth function to the compactly supported test function. -/
theorem integral_test_mul_secondDerivative {ψ f : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hf : ContDiff ℝ 2 f) (hs : HasCompactSupport ψ) (v w : E) :
    (∫ x, ψ x * fderiv ℝ (fun y => fderiv ℝ f y w) x v ∂μ) =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ ψ y v) x w * f x ∂μ := by
  have hψ' := contDiff_directionalDerivative (n := 1) (show ContDiff ℝ (1 + 1) ψ by convert hψ using 1 <;> norm_num) v
  have hf' := contDiff_directionalDerivative (n := 1) (show ContDiff ℝ (1 + 1) f by convert hf using 1 <;> norm_num) w
  have hψ₁ := hψ.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  have hf₁ := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  rw [integral_test_mul_derivative hψ₁ hf' hs v,
    integral_test_mul_derivative hψ' hf₁ (hs.fderiv_apply ℝ v) w, neg_neg]

end

end Uniruledness.AbelianCover

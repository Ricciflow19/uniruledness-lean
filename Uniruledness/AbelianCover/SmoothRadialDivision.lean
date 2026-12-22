import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Smooth division by a radial coordinate at the zero section. -/

namespace Uniruledness.AbelianCover

open MeasureTheory Set
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average radial derivative defines the smooth quotient of
`f(r,x) - f(0,x)` by `r`. -/
def smoothRadialQuotient (f : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ f (p.1 * t, p.2) (1, 0)

private theorem smoothRadialDerivative_contDiff (f : ℝ × E → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p ((1 : ℝ), (0 : E))) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smoothRadialQuotient_contDiff (f : ℝ × E → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (smoothRadialQuotient f) := by
  let g (p : ℝ × E) (t : ℝ) := fderiv ℝ f (p.1 * t, p.2) (1, 0)
  have hMap : ContDiff ℝ ∞ (fun z : (ℝ × E) × ℝ => (z.1.1 * z.2, z.1.2)) :=
    ((contDiff_fst.comp contDiff_fst).mul contDiff_snd).prodMk (contDiff_snd.comp contDiff_fst)
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := (smoothRadialDerivative_contDiff f hf).comp hMap
  have h := ContDiff.parametric_integral (μ := volume) (f := g) (s₀ := Ioc (0 : ℝ) 1)
    isCompact_Icc Ioc_subset_Icc_self (by simp [Real.volume_Ioc]) hg
  unfold smoothRadialQuotient
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h

theorem mul_smoothRadialQuotient (f : ℝ × E → ℝ) (hf : ContDiff ℝ ∞ f) (r : ℝ) (x : E) :
    r * smoothRadialQuotient f (r, x) = f (r, x) - f (0, x) := by
  let D (t : ℝ) := fderiv ℝ f (t, x) ((1 : ℝ), (0 : E))
  have hD : Continuous D := (smoothRadialDerivative_contDiff f hf).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hDeriv (t : ℝ) : HasDerivAt (fun s : ℝ => f (s, x)) (D t) t := by
    let L := ContinuousLinearMap.inl ℝ ℝ E
    have hL : HasFDerivAt (fun s : ℝ => (s, x)) L t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    exact ((hf.differentiable (by simp) (t, x)).hasFDerivAt.comp t hL).hasDerivAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv t) (hD.intervalIntegrable 0 r)
  have hScale := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) D r
  simp only [smul_eq_mul, mul_zero, mul_one] at hScale
  exact hScale.trans hFTC

/-- A smooth function vanishing at radius zero factors smoothly through
the radial coordinate. -/
theorem smoothRadialQuotient_factor (f : ℝ × E → ℝ) (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ x, f (0, x) = 0) (r : ℝ) (x : E) : f (r, x) = r * smoothRadialQuotient f (r, x) := by
  rw [mul_smoothRadialQuotient f hf r x, h₀, sub_zero]

end

end Uniruledness.AbelianCover

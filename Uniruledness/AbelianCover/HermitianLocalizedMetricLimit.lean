import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Uniruledness.AbelianCover.CompactSupportSecondDerivativeIntegral
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization

/-!
# Weak convergence of differences in localized logarithmic densities
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff Topology

noncomputable section

/-- Against an integrable test function, the difference in localized
logarithmic densities tends to zero when the normal zero set is null. -/
theorem tendsto_integral_localizedMetricLogDifference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {m t ψ : X → ℝ} (hm : Measurable m) (ht : Measurable t)
    (hψ : Integrable ψ μ) {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hM : ∀ᵐ x ∂μ, a ≤ m x ∧ m x ≤ b) (hT : ∀ᵐ x ∂μ, 0 < t x) :
    Tendsto (fun δ => ∫ x, ψ x * localizedMetricLogDifference δ (m x) (t x) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨B, hB, hBound⟩ := localizedMetricLogDifference_bounded ha ha₁ hb
  suffices h : Tendsto (fun δ => ∫ x, ψ x * localizedMetricLogDifference δ (m x) (t x) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) by simpa only [integral_zero] using h
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖ψ x‖ * B)
    ?_ ?_ (hψ.norm.mul_const B) ?_
  · filter_upwards with δ
    exact hψ.aestronglyMeasurable.mul (measurable_localizedMetricLogDifference δ hm ht).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
    filter_upwards [hM, hT] with x hmx htx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound hδ hmx.1 hmx.2 htx.le) (norm_nonneg _)
  · filter_upwards [hM, hT] with x hmx htx
    have hp : 0 < min (t x) (m x * t x) := lt_min htx (mul_pos (ha.trans_le hmx.1) htx)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with δ hδ hlt
    change δ < min (t x) (m x * t x) at hlt
    have hle := le_min_iff.mp hlt.le
    rw [localizedMetricLogDifference_eq_zero hδ (ha.trans_le hmx.1) htx hle.1 hle.2, mul_zero]

/-- The difference of two localized logarithmic densities also tends
to zero after taking two derivatives and testing against a compactly
supported function. -/
theorem tendsto_integral_test_mul_localizedMetricLogDifference_secondDerivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {m t ψ : E → ℝ}
    (hm : ContDiff ℝ 2 m) (ht : ContDiff ℝ 2 t) (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ)
    (hm₀ : ∀ x, 0 < m x) (ht₀ : ∀ x, 0 ≤ t x)
    {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hM : ∀ᵐ x ∂μ, a ≤ m x ∧ m x ≤ b) (hT : ∀ᵐ x ∂μ, 0 < t x) (v w : E) :
    Tendsto (fun δ => ∫ x, ψ x *
      fderiv ℝ (fun y => fderiv ℝ (fun z => localizedMetricLogDifference δ (m z) (t z)) y w) x v ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let D (x : E) := fderiv ℝ (fun y => fderiv ℝ ψ y v) x w
  have hFirst : ContDiff ℝ 1 (fun y => fderiv ℝ ψ y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hψ.fderiv_right (by norm_num))
  have hD : Continuous D :=
    (ContinuousLinearMap.apply ℝ ℝ w).continuous.comp (hFirst.continuous_fderiv (by norm_num))
  have hDInt := hD.integrable_of_hasCompactSupport ((hSupp.fderiv_apply ℝ v).fderiv_apply ℝ w) (μ := μ)
  apply (tendsto_integral_localizedMetricLogDifference μ hm.continuous.measurable
    ht.continuous.measurable hDInt ha ha₁ hb hM hT).congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  exact (integral_test_mul_secondDerivative hψ
    (localizedMetricLogDifference_contDiff hm ht hm₀ ht₀ hδ) hSupp v w (μ := μ)).symm

/-- In constant coordinate directions the curvature difference
between localized metrics converges weakly to zero. -/
theorem tendsto_integral_test_localizedMetricCurvature_difference
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] {m t ψ : E → ℝ}
    (hm : ContDiff ℝ 2 m) (ht : ContDiff ℝ 2 t) (hψ : ContDiff ℝ 2 ψ) (hSupp : HasCompactSupport ψ)
    (hm₀ : ∀ x, 0 < m x) (ht₀ : ∀ x, 0 ≤ t x)
    {a b : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b)
    (hM : ∀ᵐ x ∂μ, a ≤ m x ∧ m x ≤ b) (hT : ∀ᵐ x ∂μ, 0 < t x) (v w : E) :
    Tendsto (fun δ => ∫ x, ψ x *
      extDeriv (complexPotentialOneForm (fun z => localizedMetricLogDifference δ (m z) (t z))) x ![v, w] ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let f (δ : ℝ) (z : E) := localizedMetricLogDifference δ (m z) (t z)
  let H (δ : ℝ) (u u' : E) (x : E) := fderiv ℝ (fun y => fderiv ℝ (f δ) y u') x u
  let hLim := tendsto_integral_test_mul_localizedMetricLogDifference_secondDerivative
    μ hm ht hψ hSupp hm₀ ht₀ ha ha₁ hb hM hT
  have hDiff := (hLim w (Complex.I • v)).sub (hLim v (Complex.I • w))
  rw [sub_self] at hDiff
  apply hDiff.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  have hf : ContDiff ℝ 2 (f δ) := localizedMetricLogDifference_contDiff hm ht hm₀ ht₀ hδ
  have hD : ContDiff ℝ 1 (fderiv ℝ (f δ)) := hf.fderiv_right (by norm_num)
  have hCont (u u' : E) : Continuous (H δ u u') := by
    have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ (f δ) y u') :=
      (ContinuousLinearMap.apply ℝ ℝ u').contDiff.comp hD
    exact (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp (h1.continuous_fderiv one_ne_zero)
  have hInt (u u' : E) : Integrable (fun x => ψ x * H δ u u' x) μ :=
    (hψ.continuous.mul (hCont u u')).integrable_of_hasCompactSupport hSupp.mul_right
  change (∫ x, ψ x * H δ w (Complex.I • v) x ∂μ) - (∫ x, ψ x * H δ v (Complex.I • w) x ∂μ) = _
  rw [← integral_sub (hInt w (Complex.I • v)) (hInt v (Complex.I • w))]
  apply integral_congr_ae
  filter_upwards with x
  have hEval (u u' : E) : H δ u u' x = fderiv ℝ (fderiv ℝ (f δ)) x u u' := by
    let L := ContinuousLinearMap.apply ℝ ℝ u'
    have hD' := L.hasFDerivAt.comp x (hD.differentiable (by norm_num) x).hasFDerivAt
    exact congrArg (fun A : E →L[ℝ] ℝ => A u) hD'.fderiv
  change ψ x * H δ w (Complex.I • v) x - ψ x * H δ v (Complex.I • w) x =
    ψ x * extDeriv (complexPotentialOneForm (f δ)) x ![v, w]
  rw [← mul_sub, extDeriv_complexPotentialOneForm_apply hf.contDiffAt, hEval, hEval]

end

end Uniruledness.AbelianCover

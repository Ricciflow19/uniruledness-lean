import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Concentrating an integrable density along the normal coordinate
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- After rescaling the complex normal coordinate, integration against
an integrable normal density converges to its mass times evaluation
of the test function along the zero section. -/
theorem tendsto_normalCoordinate_rescaledIntegral (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure ℂ) [SFinite ν] (k : ℂ → ℝ) (hk : Integrable k ν)
    (φ : X × ℂ → ℝ) (hφ : Continuous φ) (C : ℝ) (hC : ∀ q, ‖φ q‖ ≤ C) :
    Tendsto (fun r : ℝ => ∫ q : X × ℂ, φ (q.1, r • q.2) * k q.2 ∂μ.prod ν)
      (𝓝 0) (𝓝 ((∫ x, φ (x, 0) ∂μ) * ∫ z, k z ∂ν)) := by
  rw [← integral_prod_mul]
  have hBound : Integrable (fun q : X × ℂ => C * ‖k q.2‖) (μ.prod ν) :=
    (hk.norm.comp_snd μ).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence (fun q : X × ℂ => C * ‖k q.2‖) ?_ ?_ hBound ?_
  · filter_upwards with r
    have hMap : Continuous (fun q : X × ℂ => (q.1, r • q.2)) :=
      continuous_fst.prodMk (continuous_snd.const_smul r)
    exact (hφ.comp hMap).aestronglyMeasurable.mul (hk.comp_snd μ).aestronglyMeasurable
  · filter_upwards with r
    filter_upwards with q
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · filter_upwards with q
    have hMap : Continuous (fun r : ℝ => (q.1, r • q.2)) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    have hLim := ((hφ.comp hMap).mul continuous_const : Continuous (fun r : ℝ =>
      φ (q.1, r • q.2) * k q.2)).continuousAt (x := 0)
    change Tendsto (fun r : ℝ => φ (q.1, r • q.2) * k q.2) (𝓝 0)
      (𝓝 (φ (q.1, (0 : ℝ) • q.2) * k q.2)) at hLim
    rwa [zero_smul] at hLim

omit [SecondCountableTopology X] in
private theorem integrable_normalWeight
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure ℂ) [SFinite ν]
    (k : ℂ → ℝ) (hk : Integrable k ν)
    (φ : X × ℂ → ℝ) (hφ : Continuous φ) (C : ℝ) (hC : ∀ q, ‖φ q‖ ≤ C) :
    Integrable (fun q : X × ℂ => φ q * k q.2) (μ.prod ν) := by
  have hB := (hk.norm.comp_snd μ).const_mul C
  refine hB.mono' (hφ.aestronglyMeasurable.mul (hk.comp_snd μ).aestronglyMeasurable) ?_
  filter_upwards with q
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)

set_option maxHeartbeats 11000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Positive dilation in the normal plane has area Jacobian (r^2). -/
theorem integral_normalCoordinate_dilation
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure ℂ) [IsAddHaarMeasure ν]
    (k : ℂ → ℝ) (hk : Integrable k ν) (φ : X × ℂ → ℝ) (hφ : Continuous φ)
    (C : ℝ) (hC : ∀ q, ‖φ q‖ ≤ C) {r : ℝ} (hr : 0 < r) :
    (∫ q : X × ℂ, φ q * ((r ^ 2)⁻¹ * k (r⁻¹ • q.2)) ∂μ.prod ν) =
      ∫ q : X × ℂ, φ (q.1, r • q.2) * k q.2 ∂μ.prod ν := by
  have hI : Integrable (fun z => (r ^ 2)⁻¹ * k (r⁻¹ • z)) ν :=
    (hk.comp_smul (inv_ne_zero hr.ne')).const_mul _
  have hL := integrable_normalWeight μ ν _ hI φ hφ C hC
  let ψ (q : X × ℂ) := φ (q.1, r • q.2)
  have hψ : Continuous ψ := hφ.comp (continuous_fst.prodMk (continuous_snd.const_smul r))
  have hR := integrable_normalWeight μ ν k hk ψ hψ C fun q => hC _
  rw [integral_prod _ hL, integral_prod _ hR]
  apply integral_congr_ae
  filter_upwards with x
  let f (z : ℂ) := φ (x, r • z) * k z
  have hEq (z : ℂ) : φ (x, z) * ((r ^ 2)⁻¹ * k (r⁻¹ • z)) = (r ^ 2)⁻¹ * f (r⁻¹ • z) := by
    unfold f
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, mul_left_comm]
  simp_rw [hEq]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg ν f hr.le,
    Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]

/-- The normalized family of densities shrinking in the complex normal
direction converges to its mass times restriction to the divisor. -/
theorem tendsto_normalCoordinate_dilatedDensity
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure ℂ) [IsAddHaarMeasure ν]
    (k : ℂ → ℝ) (hk : Integrable k ν) (φ : X × ℂ → ℝ) (hφ : Continuous φ)
    (C : ℝ) (hC : ∀ q, ‖φ q‖ ≤ C) :
    Tendsto (fun r : ℝ => ∫ q : X × ℂ, φ q * ((r ^ 2)⁻¹ * k (r⁻¹ • q.2)) ∂μ.prod ν)
      (𝓝[>] (0 : ℝ)) (𝓝 ((∫ x, φ (x, 0) ∂μ) * ∫ z, k z ∂ν)) := by
  apply ((tendsto_normalCoordinate_rescaledIntegral μ ν k hk φ hφ C hC).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))] with r hr
  exact (integral_normalCoordinate_dilation μ ν k hk φ hφ C hC hr).symm

end

end Uniruledness.AbelianCover

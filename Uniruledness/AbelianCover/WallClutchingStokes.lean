import Uniruledness.AbelianCover.ComplexDiskStokes

/-!
# Curvature integration for two disks glued by inversion
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory Set Metric
open scoped Interval

noncomputable section

private theorem unit_circleMap_inverse (t : ℝ) :
    circleMap 0 1 (2 * Real.pi - t) = (circleMap 0 1 t)⁻¹ := by
  have hExp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub, sub_mul,
    Complex.exp_sub, hExp, one_div]

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Rewriting the second disk in the first coordinate changes its
circle orientation. The displayed coefficient includes the sign
that converts back to the positive orientation of the second disk. -/
theorem circleIntegral_unit_inversion_oneForm (f : ℂ → ℂ) :
    (∮ z in C((0 : ℂ), 1), z⁻¹ ^ 2 * f z⁻¹) = (∮ z in C((0 : ℂ), 1), f z) := by
  let v (t : ℝ) := circleMap 0 1 t
  let F (t : ℝ) := (v t * Complex.I) * f (v t)
  rw [circleIntegral, circleIntegral]
  change (∫ t : ℝ in 0..2 * Real.pi,
    deriv (circleMap 0 1) t * ((v t)⁻¹ ^ 2 * f (v t)⁻¹)) =
      ∫ t : ℝ in 0..2 * Real.pi, deriv (circleMap 0 1) t * f (v t)
  simp only [deriv_circleMap]
  change (∫ t : ℝ in 0..2 * Real.pi, (v t * Complex.I) * ((v t)⁻¹ ^ 2 * f (v t)⁻¹)) =
    ∫ t : ℝ in 0..2 * Real.pi, F t
  calc
    _ = ∫ t : ℝ in 0..2 * Real.pi, F (2 * Real.pi - t) := by
      apply intervalIntegral.integral_congr
      intro t _
      have hNZ : v t ≠ 0 := by
        intro h
        have hN : ‖v t‖ = 1 := by simp [v, norm_circleMap_zero]
        rw [h, norm_zero] at hN
        exact zero_ne_one hN
      change (v t * Complex.I) * ((v t)⁻¹ ^ 2 * f (v t)⁻¹) =
        v (2 * Real.pi - t) * Complex.I * f (v (2 * Real.pi - t))
      rw [show v (2 * Real.pi - t) = (v t)⁻¹ from unit_circleMap_inverse t]
      field_simp [hNZ] <;> ring
    _ = _ := by rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- When the two connection coefficients differ by the given
transition term on the gluing circle, the sum of the curvature
integrals on the disks is the period of that transition term. -/
theorem circleClutching_curvature_disk_sum_eq_period {f₁ f₂ g : ℂ → ℂ}
    (h₁ : ContDiff ℝ 1 f₁) (h₂ : ContDiff ℝ 1 f₂)
    (h : EqOn (fun z => f₁ z + z⁻¹ ^ 2 * f₂ z⁻¹) g (sphere 0 1)) :
    (∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
      (r : ℂ) * complexFormExteriorDerivative (fderiv ℝ f₁ (circleMap 0 r t))) +
    (∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
      (r : ℂ) * complexFormExteriorDerivative (fderiv ℝ f₂ (circleMap 0 r t))) =
      ∮ z in C((0 : ℂ), 1), g z := by
  have hNZ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : z ≠ 0 := by
    rintro rfl
    exact zero_ne_one (by simpa only [mem_sphere, dist_self] using hz)
  have hInv : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 1) :=
    continuousOn_id.inv₀ hNZ
  have hMult : ContinuousOn (fun z : ℂ => z⁻¹ ^ 2 * f₂ z⁻¹) (sphere 0 1) :=
    (hInv.pow 2).mul (h₂.continuous.comp_continuousOn hInv)
  have hOn₁ : ContinuousOn f₁ (sphere (0 : ℂ) 1) := h₁.continuous.continuousOn
  have hInt₁ := hOn₁.circleIntegrable (zero_le_one : (0 : ℝ) ≤ 1)
  have hInt₂ := hMult.circleIntegrable (zero_le_one : (0 : ℝ) ≤ 1)
  rw [← circleIntegral_disk_stokes f₁ h₁ (zero_le_one : (0 : ℝ) ≤ 1),
    ← circleIntegral_disk_stokes f₂ h₂ (zero_le_one : (0 : ℝ) ≤ 1),
    ← circleIntegral_unit_inversion_oneForm f₂, ← circleIntegral.integral_add hInt₁ hInt₂]
  exact circleIntegral.integral_congr zero_le_one h

end

end Uniruledness.AbelianCover

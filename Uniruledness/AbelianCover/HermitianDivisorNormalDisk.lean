import Uniruledness.AbelianCover.ComplexDiskAreaIntegral
import Uniruledness.AbelianCover.ComplexDiskStokes
import Uniruledness.AbelianCover.HermitianLineCurvature
import Uniruledness.AbelianCover.HolomorphicLineLogarithmicDifferential

/-!
# The curvature integral in the normal coordinate of a simple divisor
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric MeasureTheory Set
open scoped ContDiff Interval Topology

noncomputable section

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth positive density agreeing with the inverse squared local
equation near the edge of a transverse disk has normalized divisor mass one. -/
theorem hermitianLineCurvature_unitDisk_eq_neg_four_pi
    (m : ℂ → ℝ) (hm : ContDiff ℝ 2 m) (hPos : ∀ z, 0 < m z)
    (hBoundary : ∀ z ∈ sphere (0 : ℂ) 1, m =ᶠ[𝓝 z] fun w => (Complex.normSq w)⁻¹) :
    (∫ z in ball (0 : ℂ) 1, hermitianLineCurvature m z ![(1 : ℂ), Complex.I]) =
      -4 * Real.pi := by
  let f (w : ℂ) := Real.log (m w)
  let a (w : ℂ) := -complexPotentialDz f w
  have hf : ContDiff ℝ 2 f := hm.log fun w => (hPos w).ne'
  have ha : ContDiff ℝ 1 a := (complexPotentialDz_contDiff hf).neg
  have hEq : EqOn a (fun w : ℂ => w⁻¹) (sphere (0 : ℂ) 1) := by
    intro z hz
    have hz₀ : z ≠ 0 := by
      intro h
      subst z
      simp only [mem_sphere, dist_self, zero_ne_one] at hz
    have hl : f =ᶠ[𝓝 z] fun w => (-1 : ℝ) * Real.log (Complex.normSq w) := by
      filter_upwards [hBoundary z hz] with w hw
      change Real.log (m w) = _
      rw [hw, Real.log_inv, neg_one_mul]
    have hd : fderiv ℝ f z = fderiv ℝ (fun w => (-1 : ℝ) * Real.log (Complex.normSq w)) z :=
      hl.fderiv_eq
    have hDz : complexPotentialDz f z =
        complexPotentialDz (fun w => (-1 : ℝ) * Real.log (Complex.normSq w)) z := by
      unfold complexPotentialDz
      rw [hd]
    have hs : DifferentiableAt ℝ (fun w : ℂ => Real.log (Complex.normSq w)) z :=
      (hasFDerivAt_log_normSq_of_analytic (g := id) analyticAt_id hz₀).differentiableAt
    have hg := complexPotentialDz_log_normSq (g := id) analyticAt_id hz₀
    change complexPotentialDz (fun w => Real.log (Complex.normSq w)) z = deriv id z / z at hg
    change -complexPotentialDz f z = _
    rw [hDz, complexPotentialDz_const_mul (-1) hs, hg, deriv_id]
    simp [one_div]
  have hIntegral : (∮ z in C((0 : ℂ), 1), a z) = 2 * (Real.pi : ℂ) * Complex.I := by
    rw [circleIntegral.integral_congr zero_le_one hEq]
    have h0 : (0 : ℂ) ∈ ball 0 1 := by simp
    simpa only [sub_zero] using circleIntegral.integral_sub_inv_of_mem_ball h0
  have hStokes := circleIntegral_disk_stokes a ha (R := 1) zero_le_one
  rw [hIntegral] at hStokes
  have hIm := congrArg Complex.im hStokes
  change (2 * (Real.pi : ℂ) * Complex.I).im =
    (∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
      (r : ℂ) * complexFormExteriorDerivative (fderiv ℝ (fun y => -complexPotentialDz f y)
        (circleMap 0 r t))).im at hIm
  rw [complexPotentialDz_negative_diskCurvature_im hf] at hIm
  have hMass : realPotentialDiskCurvature f = -4 * Real.pi := by
    have hBoundaryIm : (2 * (Real.pi : ℂ) * Complex.I).im = 2 * Real.pi := by
      norm_num [Complex.mul_re]
    rw [hBoundaryIm] at hIm
    linarith
  exact ((realPotentialDiskCurvature_eq_integral_unitDisk hf).symm).trans hMass

end

end Uniruledness.AbelianCover

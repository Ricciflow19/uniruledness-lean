import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Uniruledness.AbelianCover.ComplexPotentialDiskCurvature

/-!
# Polar and area integrals of a real curvature density
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff Interval

noncomputable section

/-- The area integral of a continuous density over the unit disk
equals the radial and angular integral with the polar Jacobian. -/
theorem integral_unitDisk_eq_polar (f : ℂ → ℝ) (hf : Continuous f) :
    (∫ z in ball (0 : ℂ) 1, f z) = ∫ r : ℝ in 0..1, ∫ t : ℝ in 0..2 * Real.pi,
      r * f (circleMap 0 r t) := by
  let B := ball (0 : ℂ) 1
  let R := Ioo (0 : ℝ) 1
  let Θ := Ioo (-Real.pi) Real.pi
  let C : Set (ℝ × ℝ) := Iio 1 ×ˢ univ
  let g (p : ℝ × ℝ) := p.1 * f (circleMap 0 p.1 p.2)
  have hPolar := Complex.integral_comp_polarCoord_symm (B.indicator f)
  rw [integral_indicator measurableSet_ball] at hPolar
  change (∫ p in Complex.polarCoord.target, p.1 • B.indicator f (Complex.polarCoord.symm p)) =
    (∫ z in B, f z) at hPolar
  have hEq : EqOn (fun p => p.1 • B.indicator f (Complex.polarCoord.symm p))
      (C.indicator g) Complex.polarCoord.target := by
    intro p hp
    rw [Complex.polarCoord_target] at hp
    have hPos : 0 < p.1 := hp.1
    have hB : Complex.polarCoord.symm p ∈ B ↔ p ∈ C := by
      simp [B, C, mem_ball, dist_zero_right, abs_of_pos hPos]
    have hCircle : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
      simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_ofReal_mul_I]
    dsimp only
    by_cases h : p ∈ C
    · rw [indicator_of_mem (hB.mpr h), indicator_of_mem h, hCircle, smul_eq_mul]
    · rw [indicator_of_notMem (fun h' => h (hB.mp h')), indicator_of_notMem h, smul_zero]
  rw [setIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hEq,
    setIntegral_indicator (measurableSet_Iio.prod MeasurableSet.univ)] at hPolar
  have hSet : Complex.polarCoord.target ∩ C = R ×ˢ Θ := by
    rw [Complex.polarCoord_target]
    ext p
    simp [C, R, Θ]
    tauto
  rw [hSet] at hPolar
  have hCircle : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap
    fun_prop
  have hg : Continuous g := continuous_fst.mul (hf.comp hCircle)
  have hInt : IntegrableOn g (R ×ˢ Θ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod g hInt] at hPolar
  rw [← hPolar, intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  have hPeriod : Function.Periodic (fun t => g (r, t)) (2 * Real.pi) := by
    intro t
    have hExp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        Complex.exp_mul_I_periodic (t : ℂ)
    simp only [g, circleMap, hExp]
  have hShift := hPeriod.intervalIntegral_add_eq (-Real.pi) 0
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hShift
  change (∫ t in Ioo (-Real.pi) Real.pi, g (r, t)) = ∫ t in 0..2 * Real.pi, g (r, t)
  rw [← hShift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    setIntegral_congr_set Ioo_ae_eq_Ioc]

/-- The polar expression for real conjugate-potential curvature is its
area integral in the positively oriented complex coordinate. -/
theorem realPotentialDiskCurvature_eq_integral_unitDisk {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) :
    realPotentialDiskCurvature f =
      ∫ z in ball (0 : ℂ) 1, extDeriv (complexPotentialOneForm f) z ![(1 : ℂ), Complex.I] := by
  rw [realPotentialDiskCurvature, integral_unitDisk_eq_polar]
  have hD : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  have hEq : (fun z => extDeriv (complexPotentialOneForm f) z ![(1 : ℂ), Complex.I]) =
      fun z => fderiv ℝ (fderiv ℝ f) z Complex.I (Complex.I • (1 : ℂ)) -
        fderiv ℝ (fderiv ℝ f) z 1 (Complex.I • Complex.I) := by
    funext z
    exact extDeriv_complexPotentialOneForm_apply hf.contDiffAt 1 Complex.I
  rw [hEq]
  exact ((hD.clm_apply continuous_const).clm_apply continuous_const).sub
    ((hD.clm_apply continuous_const).clm_apply continuous_const)

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Local integrability of the plane Cauchy kernel
-/

namespace Uniruledness.AbelianCover

open Complex MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The singularity of the plane Cauchy kernel is integrable on every
bounded disk. With polar coordinates the radial Jacobian cancels it. -/
theorem complexInv_integrableOn_ball (R : ℝ) : IntegrableOn (fun z : ℂ => z⁻¹) (ball 0 R) := by
  have hB : MeasurableSet (ball (0 : ℂ) R) := isOpen_ball.measurableSet
  refine ⟨(measurable_id.inv.aestronglyMeasurable : AEStronglyMeasurable
    (fun z : ℂ => z⁻¹) (volume.restrict (ball 0 R))), ?_⟩
  rw [hasFiniteIntegral_iff_norm, ← lintegral_indicator hB, ← Complex.lintegral_comp_polarCoord_symm]
  let S := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hEq (p : ℝ × ℝ) (hp : p ∈ Complex.polarCoord.target) :
      ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator
        (fun z => ENNReal.ofReal ‖z⁻¹‖) (Complex.polarCoord.symm p) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) p := by
    have hr : 0 < p.1 := hp.1
    have ht : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hNorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr]
    by_cases h : p.1 < R
    · have hMem : Complex.polarCoord.symm p ∈ ball (0 : ℂ) R := by
        rwa [mem_ball_zero_iff, hNorm]
      have hPS : p ∈ S := ⟨⟨hr, h⟩, ht⟩
      rw [indicator_of_mem hMem, indicator_of_mem hPS, smul_eq_mul, norm_inv, hNorm,
        ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
    · have hMem : Complex.polarCoord.symm p ∉ ball (0 : ℂ) R := by
        rwa [mem_ball_zero_iff, hNorm]
      have hPS : p ∉ S := fun hp => h hp.1.2
      rw [indicator_of_notMem hMem, indicator_of_notMem hPS, smul_zero]
  change (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
    (ball (0 : ℂ) R).indicator (fun z => ENNReal.ofReal ‖z⁻¹‖) (Complex.polarCoord.symm p)) < ∞
  rw [setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hEq]
  calc
    _ ≤ ∫⁻ p, S.indicator (fun _ => (1 : ℝ≥0∞)) p :=
      setLIntegral_le_lintegral _ _
    _ = volume S := lintegral_indicator_one hS
    _ < ∞ := by
      change (volume.prod volume) (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) < ∞
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (measure_Ioo_lt_top) (measure_Ioo_lt_top)

/-- The untruncated Cauchy kernel is locally integrable on the plane. -/
theorem complexInv_locallyIntegrable : LocallyIntegrable (fun z : ℂ => z⁻¹) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : ℂ)
  exact (complexInv_integrableOn_ball R).mono_set hR

end

end Uniruledness.AbelianCover

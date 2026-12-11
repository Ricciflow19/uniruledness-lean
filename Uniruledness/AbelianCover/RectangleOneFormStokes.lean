import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stokes on a rectangle for separate one-form coefficients
-/

namespace Uniruledness.AbelianCover

open Function MeasureTheory Set
open scoped Interval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Stokes for the one-form `A dx + B dy` on the rectangle. The
partial derivatives can be supplied separately. -/
theorem rectangleOneForm_stokes (A B dA dB : ℝ → ℝ → E)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hA : ∀ x y, HasDerivAt (A x) (dA x y) y)
    (hB : ∀ x y, HasDerivAt (fun v => B v y) (dB x y) x)
    (hDA : Continuous (uncurry dA)) (hDB : Continuous (uncurry dB)) :
    (∫ x in a..b, ∫ y in c..d, dB x y - dA x y) =
      (∫ y in c..d, B b y - B a y) - ∫ x in a..b, A x d - A x c := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let ν : Measure ℝ := volume.restrict (Ioc c d)
  have hIntegrable (f : ℝ × ℝ → E) (hf : Continuous f) : Integrable f (μ.prod ν) := by
    change Integrable f ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)))
    rw [Measure.prod_restrict]
    have hOn : IntegrableOn f (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
      hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hOn.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hIA := hIntegrable _ hDA
  have hIB := hIntegrable _ hDB
  have hEvalA (x : ℝ) : (∫ y, dA x y ∂ν) = A x d - A x c := by
    change (∫ y in Ioc c d, dA x y) = _
    rw [← intervalIntegral.integral_of_le hcd]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hA x y)
    exact (hDA.comp (continuous_const.prodMk continuous_id)).intervalIntegrable c d
  have hEvalB (y : ℝ) : (∫ x, dB x y ∂μ) = B b y - B a y := by
    change (∫ x in Ioc a b, dB x y) = _
    rw [← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hB x y)
    exact (hDB.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  change (∫ x, ∫ y, dB x y - dA x y ∂ν ∂μ) =
    (∫ y, B b y - B a y ∂ν) - ∫ x, A x d - A x c ∂μ
  calc
    _ = (∫ x, ∫ y, dB x y ∂ν ∂μ) - ∫ x, ∫ y, dA x y ∂ν ∂μ :=
      integral_integral_sub hIB hIA
    _ = (∫ y, ∫ x, dB x y ∂μ ∂ν) - ∫ x, ∫ y, dA x y ∂ν ∂μ := by
      rw [integral_integral_swap (f := dB) hIB]
    _ = _ := by simp only [hEvalA, hEvalB]

end

end Uniruledness.AbelianCover

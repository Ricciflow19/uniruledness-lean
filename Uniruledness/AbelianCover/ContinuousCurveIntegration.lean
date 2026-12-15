import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! The primitive operator on continuous curves on a compact interval. -/

namespace Uniruledness.AbelianCover

open MeasureTheory Set

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {a b : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem continuous_clampedCurve (hab : a ≤ b) (f : C(Icc a b, E)) :
    Continuous (f ∘ projIcc a b hab) := f.continuous.comp continuous_projIcc

private def continuousCurvePrimitive (hab : a ≤ b) (t₀ : Icc a b) (f : C(Icc a b, E)) : C(Icc a b, E) where
  toFun t := ∫ s in (t₀ : ℝ)..(t : ℝ), f (projIcc a b hab s)
  continuous_toFun := by
    have hf := continuous_clampedCurve hab f
    have h : Continuous (fun t : ℝ => ∫ s in (t₀ : ℝ)..t, f (projIcc a b hab s)) := by
      rw [continuous_iff_continuousAt]
      intro t
      exact (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (t₀ : ℝ) t)
        (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).continuousAt
    exact h.comp continuous_subtype_val

private theorem continuousCurvePrimitive_norm_le (hab : a ≤ b) (t₀ : Icc a b) (f : C(Icc a b, E)) :
    ‖continuousCurvePrimitive hab t₀ f‖ ≤ (b - a) * ‖f‖ := by
  apply ((continuousCurvePrimitive hab t₀ f).norm_le (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg f))).mpr
  intro t
  have hLength : |(t : ℝ) - (t₀ : ℝ)| ≤ b - a := by
    apply abs_le.mpr
    exact ⟨by linarith [t.2.1, t₀.2.2], by linarith [t.2.2, t₀.2.1]⟩
  have hIntegral := intervalIntegral.norm_integral_le_of_norm_le_const (a := (t₀ : ℝ)) (b := (t : ℝ))
    (f := fun s => f (projIcc a b hab s)) (fun s _ => ContinuousMap.norm_coe_le_norm f (projIcc a b hab s))
  exact hIntegral.trans (by simpa only [mul_comm ‖f‖ (b - a)] using (mul_le_mul_of_nonneg_left hLength (norm_nonneg f)))

/-- Integration from a fixed point of the interval gives a bounded
linear operator on the space of continuous curves. -/
def continuousCurveIntegral (hab : a ≤ b) (t₀ : Icc a b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  ({ toFun := continuousCurvePrimitive hab t₀
     map_add' := fun f g => by
       ext t
       change (∫ s in (t₀ : ℝ)..(t : ℝ), f (projIcc a b hab s) + g (projIcc a b hab s)) = _
       exact intervalIntegral.integral_add ((continuous_clampedCurve hab f).intervalIntegrable _ _)
         ((continuous_clampedCurve hab g).intervalIntegrable _ _)
     map_smul' := fun c f => by
       ext t
       change (∫ s in (t₀ : ℝ)..(t : ℝ), c • f (projIcc a b hab s)) = _
       exact intervalIntegral.integral_smul c (fun s => f (projIcc a b hab s)) } : C(Icc a b, E) →ₗ[ℝ] C(Icc a b, E)).mkContinuous
    (b - a) (continuousCurvePrimitive_norm_le hab t₀)

theorem continuousCurveIntegral_apply (hab : a ≤ b) (t₀ t : Icc a b) (f : C(Icc a b, E)) :
    continuousCurveIntegral hab t₀ f t = ∫ s in (t₀ : ℝ)..(t : ℝ), f (projIcc a b hab s) := rfl

theorem continuousCurveIntegral_opNorm_le (hab : a ≤ b) (t₀ : Icc a b) :
    ‖(continuousCurveIntegral (E := E) hab t₀)‖ ≤ b - a := by
  unfold continuousCurveIntegral
  apply LinearMap.mkContinuous_norm_le
  exact sub_nonneg.mpr hab

/-- The derivative of the primitive on the interior is the original curve. -/
theorem continuousCurveIntegral_hasDerivAt (hab : a ≤ b) (t₀ : Icc a b)
    (f : C(Icc a b, E)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => continuousCurveIntegral hab t₀ f (projIcc a b hab s))
      (f (projIcc a b hab t)) t := by
  have hf := continuous_clampedCurve hab f
  have h := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable (t₀ : ℝ) t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [continuousCurveIntegral_apply]
  congr 1
  exact congrArg Subtype.val (projIcc_of_mem hab (Ioo_subset_Icc_self hs))

end

end Uniruledness.AbelianCover

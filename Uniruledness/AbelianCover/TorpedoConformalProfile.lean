import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth radial profile with a cylindrical end
-/

namespace Uniruledness.AbelianCover

open Set MeasureTheory
open scoped ContDiff

noncomputable section

private def torpedoProfileWeight (s : ℝ) : ℝ := expNegInvGlue (1 - s)

private theorem torpedoProfileWeight_contDiff : ContDiff ℝ ∞ torpedoProfileWeight :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem torpedoProfileWeight_nonneg (s : ℝ) : 0 ≤ torpedoProfileWeight s :=
  expNegInvGlue.nonneg _

private theorem torpedoProfileWeight_pos {s : ℝ} (hs : s < 1) : 0 < torpedoProfileWeight s :=
  expNegInvGlue.pos_of_pos (sub_pos.mpr hs)

private theorem torpedoProfileWeight_eq_zero {s : ℝ} (hs : 1 ≤ s) : torpedoProfileWeight s = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)

private def torpedoProfileMass : ℝ := ∫ t in (0 : ℝ)..1, torpedoProfileWeight t

private theorem torpedoProfileMass_pos : 0 < torpedoProfileMass := by
  apply intervalIntegral.integral_pos zero_lt_one torpedoProfileWeight_contDiff.continuous.continuousOn
    (fun t _ => torpedoProfileWeight_nonneg t)
  exact ⟨0, ⟨le_rfl, zero_le_one⟩, torpedoProfileWeight_pos zero_lt_one⟩

/-- The cumulative fraction of the smooth cap profile. -/
def torpedoProfileHeight (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, torpedoProfileWeight t) / torpedoProfileMass

/-- The smooth extension of height divided by squared radius at the origin. -/
def torpedoProfileAverage (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, torpedoProfileWeight (s * t)) / torpedoProfileMass

/-- The radial conformal potential in a squared-radius coordinate. -/
def torpedoConformalPotential (s : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∫ t in (0 : ℝ)..s, torpedoProfileAverage t)

theorem torpedoProfileAverage_contDiff : ContDiff ℝ ∞ torpedoProfileAverage := by
  let f (s t : ℝ) := torpedoProfileWeight (s * t)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    torpedoProfileWeight_contDiff.comp (contDiff_fst.mul contDiff_snd)
  have h := ContDiff.parametric_integral (μ := volume) (f := f) (s₀ := Ioc (0 : ℝ) 1)
    isCompact_Icc Ioc_subset_Icc_self (by simp [Real.volume_Ioc]) hf
  unfold torpedoProfileAverage
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact h.div_const _

theorem torpedoProfileAverage_pos (s : ℝ) : 0 < torpedoProfileAverage s := by
  apply div_pos _ torpedoProfileMass_pos
  have hC : Continuous fun t : ℝ => torpedoProfileWeight (s * t) :=
    torpedoProfileWeight_contDiff.continuous.comp (continuous_const.mul continuous_id)
  apply intervalIntegral.integral_pos zero_lt_one hC.continuousOn
    (fun t _ => torpedoProfileWeight_nonneg _)
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [mul_zero]
  exact torpedoProfileWeight_pos zero_lt_one

theorem torpedoProfileHeight_eq_mul_average (s : ℝ) :
    torpedoProfileHeight s = s * torpedoProfileAverage s := by
  unfold torpedoProfileHeight torpedoProfileAverage
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
    torpedoProfileWeight s
  simp only [smul_eq_mul, mul_zero, mul_one] at h
  rw [← h, mul_div_assoc]

theorem torpedoProfileHeight_hasDerivAt (s : ℝ) :
    HasDerivAt torpedoProfileHeight (torpedoProfileWeight s / torpedoProfileMass) s := by
  have hC := torpedoProfileWeight_contDiff.continuous
  have h := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 s)
    (hC.stronglyMeasurableAtFilter _ _) hC.continuousAt
  exact h.div_const _

theorem deriv_torpedoProfileHeight_nonneg (s : ℝ) : 0 ≤ deriv torpedoProfileHeight s := by
  rw [(torpedoProfileHeight_hasDerivAt s).deriv]
  exact div_nonneg (torpedoProfileWeight_nonneg s) torpedoProfileMass_pos.le

/-- The cap height is smooth at the origin as well as at saturation. -/
theorem torpedoProfileHeight_contDiff : ContDiff ℝ ∞ torpedoProfileHeight := by
  rw [show torpedoProfileHeight = fun s => s * torpedoProfileAverage s from
    funext torpedoProfileHeight_eq_mul_average]
  exact contDiff_id.mul torpedoProfileAverage_contDiff

theorem torpedoProfileHeight_zero : torpedoProfileHeight 0 = 0 := by
  simp only [torpedoProfileHeight_eq_mul_average, zero_mul]

theorem torpedoProfileHeight_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ torpedoProfileHeight s := by
  rw [torpedoProfileHeight_eq_mul_average]
  exact mul_nonneg hs (torpedoProfileAverage_pos s).le

theorem torpedoProfileHeight_deriv_antitone : Antitone (deriv torpedoProfileHeight) := by
  intro a b hab
  rw [(torpedoProfileHeight_hasDerivAt a).deriv, (torpedoProfileHeight_hasDerivAt b).deriv]
  exact div_le_div_of_nonneg_right (expNegInvGlue.monotone (sub_le_sub_left hab 1)) torpedoProfileMass_pos.le

theorem torpedoProfileHeight_deriv_zero_pos : 0 < deriv torpedoProfileHeight 0 := by
  rw [(torpedoProfileHeight_hasDerivAt 0).deriv]
  exact div_pos (torpedoProfileWeight_pos zero_lt_one) torpedoProfileMass_pos

/-- The nonincreasing derivative bounds the height between the two
rectangles formed by its endpoint values on `[0,s]`. -/
theorem torpedoProfileHeight_deriv_bounds {s : ℝ} (hs : 0 ≤ s) :
    s * deriv torpedoProfileHeight s ≤ torpedoProfileHeight s ∧
      torpedoProfileHeight s ≤ s * deriv torpedoProfileHeight 0 := by
  have hDeriv (t : ℝ) : deriv torpedoProfileHeight t = torpedoProfileWeight t / torpedoProfileMass :=
    (torpedoProfileHeight_hasDerivAt t).deriv
  have hW : Antitone torpedoProfileWeight := fun a b hab =>
    expNegInvGlue.monotone (sub_le_sub_left hab 1)
  have hInt : IntervalIntegrable torpedoProfileWeight volume 0 s :=
    torpedoProfileWeight_contDiff.continuous.intervalIntegrable 0 s
  constructor
  · rw [hDeriv, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ torpedoProfileMass_pos.le
    have h := intervalIntegral.integral_mono_on hs (intervalIntegrable_const (μ := volume) (c := torpedoProfileWeight s)) hInt
      (fun t ht => hW ht.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h
  · rw [hDeriv, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ torpedoProfileMass_pos.le
    have h := intervalIntegral.integral_mono_on hs hInt (intervalIntegrable_const (μ := volume) (c := torpedoProfileWeight 0))
      (fun t ht => hW ht.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h

theorem torpedoProfileHeight_eq_one {s : ℝ} (hs : 1 ≤ s) : torpedoProfileHeight s = 1 := by
  have hC := torpedoProfileWeight_contDiff.continuous
  have hZero : ∫ t in (1 : ℝ)..s, torpedoProfileWeight t = 0 := by
    rw [intervalIntegral.integral_of_le hs]
    trans ∫ t in Ioc (1 : ℝ) s, (0 : ℝ)
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      exact torpedoProfileWeight_eq_zero ht.1.le
    · simp
  unfold torpedoProfileHeight
  rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 1)
    (hC.intervalIntegrable 1 s), hZero, add_zero]
  exact div_self torpedoProfileMass_pos.ne'

theorem torpedoProfileHeight_le_one {s : ℝ} (hs : 0 ≤ s) : torpedoProfileHeight s ≤ 1 := by
  by_cases hs' : 1 ≤ s
  · exact (torpedoProfileHeight_eq_one hs').le
  · apply (div_le_iff₀ torpedoProfileMass_pos).2
    rw [one_mul]
    exact intervalIntegral.integral_mono_interval le_rfl hs (le_of_not_ge hs')
      (Filter.Eventually.of_forall torpedoProfileWeight_nonneg)
      (torpedoProfileWeight_contDiff.continuous.intervalIntegrable _ _)

theorem torpedoConformalPotential_hasDerivAt (s : ℝ) :
    HasDerivAt torpedoConformalPotential (-(1 / 2 : ℝ) * torpedoProfileAverage s) s := by
  have hC := torpedoProfileAverage_contDiff.continuous
  have h := intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 s)
    (hC.stronglyMeasurableAtFilter _ _) hC.continuousAt
  exact h.const_mul _

theorem torpedoConformalPotential_contDiff : ContDiff ℝ ∞ torpedoConformalPotential := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (torpedoConformalPotential_hasDerivAt s).differentiableAt, ?_⟩
  have h : deriv torpedoConformalPotential = fun s => -(1 / 2 : ℝ) * torpedoProfileAverage s :=
    funext fun s => (torpedoConformalPotential_hasDerivAt s).deriv
  rw [h]
  exact contDiff_const.mul torpedoProfileAverage_contDiff

/-- The cap has the exact inverse-square conformal density on its
outer end, which is the radial expression of a round cylinder. -/
theorem torpedoConformalPotential_cylindricalEnd :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → Real.exp (2 * torpedoConformalPotential s) * s = C := by
  let G (s : ℝ) := torpedoConformalPotential s + Real.log s / 2
  have hDeriv (s : ℝ) (hs : 1 < s) : HasDerivAt G 0 s := by
    have hs₀ : 0 < s := zero_lt_one.trans hs
    have h := torpedoProfileHeight_eq_mul_average s
    rw [torpedoProfileHeight_eq_one hs.le] at h
    have hAvg : torpedoProfileAverage s = s⁻¹ := by
      rw [← one_div]
      exact (eq_div_iff hs₀.ne').mpr (by simpa [mul_comm] using h.symm)
    have hG := (torpedoConformalPotential_hasDerivAt s).add ((Real.hasDerivAt_log hs₀.ne').div_const 2)
    rw [hAvg, show -(1 / 2 : ℝ) * s⁻¹ + s⁻¹ / 2 = 0 by ring] at hG
    exact hG
  have hConst : Set.EqOn G (fun _ => G 2) (Ioi 1) :=
    isOpen_Ioi.eqOn_of_deriv_eq (convex_Ioi (1 : ℝ)).isPreconnected
      (fun s hs => (hDeriv s hs).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (G 2))
      (fun s hs => by simp [(hDeriv s hs).deriv])
      (by norm_num : (2 : ℝ) ∈ Ioi 1) rfl
  refine ⟨Real.exp (2 * G 2), Real.exp_pos _, fun s hs => ?_⟩
  have h := hConst hs
  change torpedoConformalPotential s + Real.log s / 2 = G 2 at h
  have hLog : 2 * torpedoConformalPotential s + Real.log s = 2 * G 2 := by linarith
  have hExp := congrArg Real.exp hLog
  rwa [Real.exp_add, Real.exp_log (zero_lt_one.trans hs)] at hExp

end

end Uniruledness.AbelianCover

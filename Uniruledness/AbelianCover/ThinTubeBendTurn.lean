import Uniruledness.AbelianCover.TorpedoConformalProfile

/-!
# Smooth transition functions for bending a thin tube
-/

namespace Uniruledness.AbelianCover

open MeasureTheory Set
open scoped ContDiff

noncomputable section

/-- A primitive with value zero at the origin. -/
def primitiveAtZero (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, f t

theorem primitiveAtZero_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (primitiveAtZero f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem primitiveAtZero_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (primitiveAtZero f) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (primitiveAtZero_hasDerivAt hf.continuous s).differentiableAt, ?_⟩
  rw [show deriv (primitiveAtZero f) = f from funext fun s => (primitiveAtZero_hasDerivAt hf.continuous s).deriv]
  exact hf

private def thinTubeBendInput (ε t : ℝ) : ℝ := ε * primitiveAtZero Real.smoothTransition t

/-- A smooth progress variable for a bend, increasing from zero to one. -/
def thinTubeBendTurn (ε t : ℝ) : ℝ := torpedoProfileHeight (thinTubeBendInput ε t)

private theorem thinTubeBendInput_contDiff (ε : ℝ) : ContDiff ℝ ∞ (thinTubeBendInput ε) :=
  contDiff_const.mul (primitiveAtZero_contDiff Real.smoothTransition.contDiff)

theorem thinTubeBendTurn_contDiff (ε : ℝ) : ContDiff ℝ ∞ (thinTubeBendTurn ε) :=
  torpedoProfileHeight_contDiff.comp (thinTubeBendInput_contDiff ε)

private theorem thinTubeBendInput_eq_zero (ε : ℝ) {t : ℝ} (ht : t ≤ 0) : thinTubeBendInput ε t = 0 := by
  have hEq : Set.EqOn Real.smoothTransition (fun _ => 0) (uIcc 0 t) := by
    intro u hu
    rw [uIcc_of_ge ht] at hu
    exact Real.smoothTransition.zero_of_nonpos hu.2
  unfold thinTubeBendInput primitiveAtZero
  rw [intervalIntegral.integral_congr hEq]
  simp

theorem thinTubeBendTurn_eq_zero (ε : ℝ) {t : ℝ} (ht : t ≤ 0) : thinTubeBendTurn ε t = 0 := by
  rw [thinTubeBendTurn, thinTubeBendInput_eq_zero ε ht, torpedoProfileHeight_zero]

private theorem thinTubeBendInput_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ thinTubeBendInput ε t := by
  by_cases ht : t ≤ 0
  · rw [thinTubeBendInput_eq_zero ε ht]
  · apply mul_nonneg hε
    exact intervalIntegral.integral_nonneg (le_of_not_ge ht) fun u _ => Real.smoothTransition.nonneg u

private theorem thinTubeBendInput_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) : thinTubeBendInput ε t ≤ ε * t := by
  have h := intervalIntegral.integral_mono_on ht (Real.smoothTransition.continuous.intervalIntegrable 0 t)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) (fun u _ => Real.smoothTransition.le_one u)
  have h' : primitiveAtZero Real.smoothTransition t ≤ t := by
    simpa [primitiveAtZero, intervalIntegral.integral_const, smul_eq_mul] using h
  exact mul_le_mul_of_nonneg_left h' hε

private theorem thinTubeBendInput_ge {ε t : ℝ} (hε : 0 ≤ ε) (ht : 1 ≤ t) :
    ε * (t - 1) ≤ thinTubeBendInput ε t := by
  have hC := Real.smoothTransition.continuous
  have hEq : Set.EqOn Real.smoothTransition (fun _ => 1) (uIcc 1 t) := by
    intro u hu
    rw [uIcc_of_le ht] at hu
    exact Real.smoothTransition.one_of_one_le hu.1
  have hInner : ∫ u in (1 : ℝ)..t, Real.smoothTransition u = t - 1 := by
    rw [intervalIntegral.integral_congr hEq]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have hFirst : 0 ≤ ∫ u in (0 : ℝ)..1, Real.smoothTransition u :=
    intervalIntegral.integral_nonneg zero_le_one fun u _ => Real.smoothTransition.nonneg u
  unfold thinTubeBendInput primitiveAtZero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 1)
    (hC.intervalIntegrable 1 t), hInner]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hFirst) hε

theorem thinTubeBendTurn_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : 1 + ε⁻¹ ≤ t) : thinTubeBendTurn ε t = 1 := by
  have ht' : 1 ≤ t := (le_add_of_nonneg_right (inv_nonneg.mpr hε.le)).trans ht
  have h : 1 ≤ ε * (t - 1) := by
    calc
      _ = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
  exact torpedoProfileHeight_eq_one (h.trans (thinTubeBendInput_ge hε.le ht'))

theorem thinTubeBendTurn_bounds {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ thinTubeBendTurn ε t ∧ thinTubeBendTurn ε t ≤ 1 :=
  ⟨torpedoProfileHeight_nonneg (thinTubeBendInput_nonneg hε t),
    torpedoProfileHeight_le_one (thinTubeBendInput_nonneg hε t)⟩

theorem thinTubeBendTurn_le_mul {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    thinTubeBendTurn ε t ≤ deriv torpedoProfileHeight 0 * ε * t := by
  calc
    _ ≤ thinTubeBendInput ε t * deriv torpedoProfileHeight 0 :=
      (torpedoProfileHeight_deriv_bounds (thinTubeBendInput_nonneg hε t)).2
    _ ≤ (ε * t) * deriv torpedoProfileHeight 0 :=
      mul_le_mul_of_nonneg_right (thinTubeBendInput_le hε ht) (deriv_torpedoProfileHeight_nonneg 0)
    _ = _ := by ring

private theorem thinTubeBendTurn_deriv (ε t : ℝ) :
    deriv (thinTubeBendTurn ε) t = deriv torpedoProfileHeight (thinTubeBendInput ε t) * (ε * Real.smoothTransition t) := by
  have h := (torpedoProfileHeight_hasDerivAt (thinTubeBendInput ε t)).comp t
    ((primitiveAtZero_hasDerivAt Real.smoothTransition.continuous t).const_mul ε)
  rw [(torpedoProfileHeight_hasDerivAt (thinTubeBendInput ε t)).deriv]
  exact h.deriv

theorem thinTubeBendTurn_deriv_nonneg {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : 0 ≤ deriv (thinTubeBendTurn ε) t := by
  rw [thinTubeBendTurn_deriv]
  exact mul_nonneg (deriv_torpedoProfileHeight_nonneg _) (mul_nonneg hε (Real.smoothTransition.nonneg _))

theorem thinTubeBendTurn_deriv_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    deriv (thinTubeBendTurn ε) t ≤ deriv torpedoProfileHeight 0 * ε := by
  rw [thinTubeBendTurn_deriv]
  have hσ : ε * Real.smoothTransition t ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) hε
  exact mul_le_mul (torpedoProfileHeight_deriv_antitone (thinTubeBendInput_nonneg hε t)) hσ
    (mul_nonneg hε (Real.smoothTransition.nonneg _)) (deriv_torpedoProfileHeight_nonneg 0)

theorem thinTubeBendTurn_deriv_le_div {ε t : ℝ} (hε : 0 ≤ ε) (ht : 1 < t) :
    deriv (thinTubeBendTurn ε) t ≤ thinTubeBendTurn ε t / (t - 1) := by
  rw [thinTubeBendTurn_deriv, Real.smoothTransition.one_of_one_le ht.le, mul_one]
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  calc
    _ = (ε * (t - 1)) * deriv torpedoProfileHeight (thinTubeBendInput ε t) := by ring
    _ ≤ thinTubeBendInput ε t * deriv torpedoProfileHeight (thinTubeBendInput ε t) :=
      mul_le_mul_of_nonneg_right (thinTubeBendInput_ge hε ht.le) (deriv_torpedoProfileHeight_nonneg _)
    _ ≤ _ := (torpedoProfileHeight_deriv_bounds (thinTubeBendInput_nonneg hε t)).1

end

end Uniruledness.AbelianCover

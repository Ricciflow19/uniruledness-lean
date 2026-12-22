import Uniruledness.AbelianCover.ThinTubeBendTurn

/-!
# A smooth tube radius with exact cylindrical and linear regions
-/

namespace Uniruledness.AbelianCover

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/-- The constant radius at the cylindrical end. -/
def thinTubeBendInnerRadius (ε S : ℝ) : ℝ := S * Real.exp (-(1 + ε⁻¹))

/-- The outward radial speed of the bend. -/
def thinTubeBendVelocity (ε S s : ℝ) : ℝ :=
  if 0 < s then 1 - thinTubeBendTurn ε (Real.log (S / s)) else 0

/-- The radius is the primitive of the velocity, based at the cylindrical radius. -/
def thinTubeBendRadius (ε S s : ℝ) : ℝ :=
  thinTubeBendInnerRadius ε S + primitiveAtZero (thinTubeBendVelocity ε S) s

theorem thinTubeBendInnerRadius_pos (ε : ℝ) {S : ℝ} (hS : 0 < S) : 0 < thinTubeBendInnerRadius ε S :=
  mul_pos hS (Real.exp_pos _)

theorem thinTubeBendInnerRadius_lt {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) : thinTubeBendInnerRadius ε S < S := by
  have h : 0 < 1 + ε⁻¹ := add_pos zero_lt_one (inv_pos.mpr hε)
  simpa only [thinTubeBendInnerRadius, mul_one] using
    mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h)) hS

theorem thinTubeBendVelocity_eq_zero {ε S s : ℝ} (hε : 0 < ε) (hS : 0 < S)
    (hs : s ≤ thinTubeBendInnerRadius ε S) : thinTubeBendVelocity ε S s = 0 := by
  unfold thinTubeBendVelocity
  split_ifs with hs₀
  · let T := 1 + ε⁻¹
    have hRadius : Real.exp T * thinTubeBendInnerRadius ε S = S := by
      unfold thinTubeBendInnerRadius
      rw [← mul_assoc, mul_comm (Real.exp T) S, mul_assoc, ← Real.exp_add]
      simp [T]
    have hLog : T ≤ Real.log (S / s) := (Real.le_log_iff_exp_le (div_pos hS hs₀)).mpr
      ((le_div_iff₀ hs₀).mpr (hRadius ▸ mul_le_mul_of_nonneg_left hs (Real.exp_pos T).le))
    rw [thinTubeBendTurn_eq_one hε hLog, sub_self]
  · rfl

theorem thinTubeBendVelocity_eq_one (ε : ℝ) {S s : ℝ} (hS : 0 < S) (hs : S ≤ s) : thinTubeBendVelocity ε S s = 1 := by
  have hs₀ : 0 < s := hS.trans_le hs
  simp [thinTubeBendVelocity, hs₀, thinTubeBendTurn_eq_zero ε
    (Real.log_nonpos (div_nonneg hS.le hs₀.le) ((div_le_one₀ hs₀).mpr hs))]

theorem thinTubeBendVelocity_bounds {ε : ℝ} (hε : 0 ≤ ε) (S s : ℝ) :
    0 ≤ thinTubeBendVelocity ε S s ∧ thinTubeBendVelocity ε S s ≤ 1 := by
  unfold thinTubeBendVelocity
  split_ifs
  · obtain ⟨h₀, h₁⟩ := thinTubeBendTurn_bounds hε (Real.log (S / s))
    exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem thinTubeBendVelocity_contDiff {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) :
    ContDiff ℝ ∞ (thinTubeBendVelocity ε S) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : 0 < s
  · have hLog : ContDiffAt ℝ ∞ (fun u : ℝ => Real.log (S / u)) s :=
      (contDiffAt_const.div contDiffAt_id hs.ne').log (div_ne_zero hS.ne' hs.ne')
    have hF : ContDiffAt ℝ ∞ (fun u : ℝ => 1 - thinTubeBendTurn ε (Real.log (S / u))) s :=
      contDiffAt_const.sub ((thinTubeBendTurn_contDiff ε).contDiffAt.comp s hLog)
    exact hF.congr_of_eventuallyEq ((isOpen_Ioi.eventually_mem (show s ∈ Ioi (0 : ℝ) from hs)).mono fun u hu => by
      simp [thinTubeBendVelocity, (show 0 < u from hu)])
  · have hs' : s ∈ Iio (thinTubeBendInnerRadius ε S) := (le_of_not_gt hs).trans_lt (thinTubeBendInnerRadius_pos ε hS)
    exact contDiffAt_const.congr_of_eventuallyEq ((isOpen_Iio.eventually_mem hs').mono fun _ hu =>
      thinTubeBendVelocity_eq_zero hε hS hu.le)

private theorem log_ratio_hasDerivAt {S s : ℝ} (hS : 0 < S) (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => Real.log (S / u)) (-s⁻¹) s := by
  have h := (hasDerivAt_const s (Real.log S)).sub (Real.hasDerivAt_log hs.ne')
  rw [zero_sub] at h
  exact h.congr_of_eventuallyEq ((isOpen_Ioi.eventually_mem (show s ∈ Ioi (0 : ℝ) from hs)).mono fun u hu =>
    Real.log_div hS.ne' (show 0 < u from hu).ne')

theorem thinTubeBendVelocity_deriv_pos_argument (ε : ℝ) {S s : ℝ} (hS : 0 < S) (hs : 0 < s) :
    deriv (thinTubeBendVelocity ε S) s = deriv (thinTubeBendTurn ε) (Real.log (S / s)) / s := by
  have hW := ((thinTubeBendTurn_contDiff ε).differentiable (by simp) _).hasDerivAt.comp s (log_ratio_hasDerivAt hS hs)
  have h := (hasDerivAt_const s (1 : ℝ)).sub hW
  have hEq : thinTubeBendVelocity ε S =ᶠ[𝓝 s] fun u => 1 - (thinTubeBendTurn ε ∘ fun t => Real.log (S / t)) u :=
    (isOpen_Ioi.eventually_mem (show s ∈ Ioi (0 : ℝ) from hs)).mono fun u hu => by
      simp [thinTubeBendVelocity, (show 0 < u from hu)]
  rw [(h.congr_of_eventuallyEq hEq).deriv, zero_sub, div_eq_mul_inv]
  ring

theorem thinTubeBendRadius_contDiff {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) :
    ContDiff ℝ ∞ (thinTubeBendRadius ε S) :=
  contDiff_const.add (primitiveAtZero_contDiff (thinTubeBendVelocity_contDiff hε hS))

theorem thinTubeBendRadius_hasDerivAt {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) (s : ℝ) :
    HasDerivAt (thinTubeBendRadius ε S) (thinTubeBendVelocity ε S s) s :=
  (primitiveAtZero_hasDerivAt (thinTubeBendVelocity_contDiff hε hS).continuous s).const_add _

theorem thinTubeBendRadius_deriv {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) :
    deriv (thinTubeBendRadius ε S) = thinTubeBendVelocity ε S :=
  funext fun s => (thinTubeBendRadius_hasDerivAt hε hS s).deriv

/-- The radius is exactly constant on the inner interval. -/
theorem thinTubeBendRadius_eq_inner {ε S s : ℝ} (hε : 0 < ε) (hS : 0 < S)
    (hs : s ≤ thinTubeBendInnerRadius ε S) : thinTubeBendRadius ε S s = thinTubeBendInnerRadius ε S := by
  have hEq : Set.EqOn (thinTubeBendVelocity ε S) (fun _ => 0) (uIcc 0 s) := by
    intro u hu
    exact thinTubeBendVelocity_eq_zero hε hS (hu.2.trans (max_le (thinTubeBendInnerRadius_pos ε hS).le hs))
  unfold thinTubeBendRadius primitiveAtZero
  rw [intervalIntegral.integral_congr hEq]
  simp

/-- The radius agrees with a linear unit-speed coordinate on the outer interval. -/
theorem thinTubeBendRadius_eq_outer {ε S s : ℝ} (hε : 0 < ε) (hS : 0 < S) (hs : S ≤ s) :
    thinTubeBendRadius ε S s = thinTubeBendRadius ε S S + (s - S) := by
  have hC := (thinTubeBendVelocity_contDiff hε hS).continuous
  have hEq : Set.EqOn (thinTubeBendVelocity ε S) (fun _ => 1) (uIcc S s) := by
    intro u hu
    rw [uIcc_of_le hs] at hu
    exact thinTubeBendVelocity_eq_one ε hS hu.1
  unfold thinTubeBendRadius primitiveAtZero
  rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 S) (hC.intervalIntegrable S s),
    intervalIntegral.integral_congr hEq, intervalIntegral.integral_const]
  simp [smul_eq_mul, add_assoc]

theorem thinTubeBendRadius_pos {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) (s : ℝ) :
    0 < thinTubeBendRadius ε S s := by
  by_cases hs : 0 ≤ s
  · exact add_pos_of_pos_of_nonneg (thinTubeBendInnerRadius_pos ε hS)
      (intervalIntegral.integral_nonneg hs fun u _ => (thinTubeBendVelocity_bounds hε.le S u).1)
  · rw [thinTubeBendRadius_eq_inner hε hS ((le_of_not_ge hs).trans (thinTubeBendInnerRadius_pos ε hS).le)]
    exact thinTubeBendInnerRadius_pos ε hS

theorem thinTubeBendRadius_le_inner_add {ε S s : ℝ} (hε : 0 < ε) (hS : 0 < S) (hs : 0 ≤ s) :
    thinTubeBendRadius ε S s ≤ thinTubeBendInnerRadius ε S + s := by
  have h := intervalIntegral.integral_mono_on hs ((thinTubeBendVelocity_contDiff hε hS).continuous.intervalIntegrable 0 s)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℝ))) (fun u _ => (thinTubeBendVelocity_bounds hε.le S u).2)
  have h' : primitiveAtZero (thinTubeBendVelocity ε S) s ≤ s := by
    simpa [primitiveAtZero, intervalIntegral.integral_const, smul_eq_mul] using h
  exact add_le_add le_rfl h'

theorem thinTubeBendRadius_lt_three_mul {ε S s : ℝ} (hε : 0 < ε) (hS : 0 < S) (hs : s < 2 * S) :
    thinTubeBendRadius ε S s < 3 * S := by
  have hInner := thinTubeBendInnerRadius_lt hε hS
  by_cases h₀ : 0 ≤ s
  · linarith [thinTubeBendRadius_le_inner_add hε hS h₀]
  · rw [thinTubeBendRadius_eq_inner hε hS ((le_of_not_ge h₀).trans (thinTubeBendInnerRadius_pos ε hS).le)]
    linarith

end

end Uniruledness.AbelianCover

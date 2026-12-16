import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A compact parameter for a connecting orbit which is
regular in the radial coordinates at both ends. -/

namespace Uniruledness.AbelianCover

open Set
open scoped ContDiff

noncomputable section

private def parameterDenominator (s : ℝ) : ℝ := s ^ 2 + (1 - s) ^ 2

private theorem parameterDenominator_pos (s : ℝ) : 0 < parameterDenominator s := by
  unfold parameterDenominator
  nlinarith [sq_nonneg (s - 1 / 2)]

/-- Smooth radial parameter from the initial endpoint. -/
def connectingOrbitInitialRadius (a b s : ℝ) : ℝ :=
  Real.sqrt (b - a) * s / Real.sqrt (parameterDenominator s)

/-- Smooth radial parameter from the terminal endpoint. -/
def connectingOrbitTerminalRadius (a b s : ℝ) : ℝ :=
  connectingOrbitInitialRadius a b (1 - s)

/-- Height of the compact parameter, extending smoothly on
both sides of the critical endpoints. -/
def connectingOrbitCompactHeight (a b s : ℝ) : ℝ :=
  a + (b - a) * s ^ 2 / parameterDenominator s

theorem contDiff_connectingOrbitInitialRadius (a b : ℝ) :
    ContDiff ℝ ∞ (connectingOrbitInitialRadius a b) := by
  have hD : ContDiff ℝ ∞ parameterDenominator :=
    (contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2)
  have hS : ContDiff ℝ ∞ (fun s => Real.sqrt (parameterDenominator s)) :=
    hD.sqrt (fun s => (parameterDenominator_pos s).ne')
  exact (contDiff_const.mul contDiff_id).div hS
    (fun s => (Real.sqrt_pos.2 (parameterDenominator_pos s)).ne')

theorem contDiff_connectingOrbitTerminalRadius (a b : ℝ) :
    ContDiff ℝ ∞ (connectingOrbitTerminalRadius a b) :=
  (contDiff_connectingOrbitInitialRadius a b).comp (contDiff_const.sub contDiff_id)

theorem connectingOrbitInitialRadius_zero (a b : ℝ) : connectingOrbitInitialRadius a b 0 = 0 := by
  simp [connectingOrbitInitialRadius]

theorem connectingOrbitTerminalRadius_one (a b : ℝ) : connectingOrbitTerminalRadius a b 1 = 0 := by
  simp [connectingOrbitTerminalRadius, connectingOrbitInitialRadius_zero]

theorem connectingOrbitInitialRadius_pos {a b s : ℝ} (hab : a < b) (hs : 0 < s) :
    0 < connectingOrbitInitialRadius a b s :=
  div_pos (mul_pos (Real.sqrt_pos.2 (sub_pos.mpr hab)) hs)
    (Real.sqrt_pos.2 (parameterDenominator_pos s))

theorem connectingOrbitTerminalRadius_pos {a b s : ℝ} (hab : a < b) (hs : s < 1) :
    0 < connectingOrbitTerminalRadius a b s :=
  connectingOrbitInitialRadius_pos hab (sub_pos.mpr hs)

theorem connectingOrbitInitialRadius_neg {a b s : ℝ} (hab : a < b) (hs : s < 0) :
    connectingOrbitInitialRadius a b s < 0 :=
  div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (sub_pos.mpr hab)) hs)
    (Real.sqrt_pos.2 (parameterDenominator_pos s))

theorem connectingOrbitTerminalRadius_neg {a b s : ℝ} (hab : a < b) (hs : 1 < s) :
    connectingOrbitTerminalRadius a b s < 0 :=
  connectingOrbitInitialRadius_neg hab (sub_neg.mpr hs)

theorem connectingOrbitCompactHeight_initial {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    connectingOrbitCompactHeight a b s = a + connectingOrbitInitialRadius a b s ^ 2 := by
  unfold connectingOrbitCompactHeight connectingOrbitInitialRadius
  rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (parameterDenominator_pos s).le]

theorem connectingOrbitCompactHeight_terminal {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    connectingOrbitCompactHeight a b s = b - connectingOrbitTerminalRadius a b s ^ 2 := by
  unfold connectingOrbitTerminalRadius connectingOrbitInitialRadius connectingOrbitCompactHeight
  rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (parameterDenominator_pos (1 - s)).le]
  have hD : parameterDenominator (1 - s) = parameterDenominator s := by
    unfold parameterDenominator
    ring
  rw [hD]
  field_simp [(parameterDenominator_pos s).ne']
  unfold parameterDenominator
  ring

theorem connectingOrbitCompactHeight_zero (a b : ℝ) :
    connectingOrbitCompactHeight a b 0 = a := by simp [connectingOrbitCompactHeight]

theorem connectingOrbitCompactHeight_one (a b : ℝ) :
    connectingOrbitCompactHeight a b 1 = b := by simp [connectingOrbitCompactHeight, parameterDenominator]

theorem connectingOrbitCompactHeight_between {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    connectingOrbitCompactHeight a b s ∈ Ioo a b :=
  by
    constructor
    · rw [connectingOrbitCompactHeight_initial hab.le]
      exact lt_add_of_pos_right _ (sq_pos_of_pos (connectingOrbitInitialRadius_pos hab hs.1))
    · rw [connectingOrbitCompactHeight_terminal hab.le]
      exact sub_lt_self _ (sq_pos_of_pos (connectingOrbitTerminalRadius_pos hab hs.2))

theorem contDiff_connectingOrbitCompactHeight {a b : ℝ} (hab : a ≤ b) :
    ContDiff ℝ ∞ (connectingOrbitCompactHeight a b) := by
  have hEq : connectingOrbitCompactHeight a b = fun s => a + connectingOrbitInitialRadius a b s ^ 2 :=
    funext (connectingOrbitCompactHeight_initial hab)
  rw [hEq]
  exact contDiff_const.add ((contDiff_connectingOrbitInitialRadius a b).pow 2)

set_option maxHeartbeats 2900000 in
/-- The derivative has exactly the two endpoint zeros
when the endpoint heights are distinct. -/
theorem deriv_connectingOrbitCompactHeight_formula (a b s : ℝ) :
    deriv (connectingOrbitCompactHeight a b) s =
      2 * (b - a) * s * (1 - s) / parameterDenominator s ^ 2 := by
  have hS := (hasDerivAt_id s).pow 2
  have hN := (hasDerivAt_id s).const_sub (1 : ℝ)
  have hD := hS.add (hN.pow 2)
  have hf := ((hS.const_mul (b - a)).div hD (parameterDenominator_pos s).ne').const_add a
  have he := hf.deriv
  change deriv (connectingOrbitCompactHeight a b) s = _ at he
  rw [he]
  unfold parameterDenominator
  simp
  ring

/-- The regular part of the compact height parameter has
positive derivative. -/
theorem deriv_connectingOrbitCompactHeight_pos {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 < deriv (connectingOrbitCompactHeight a b) s := by
  rw [deriv_connectingOrbitCompactHeight_formula]
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) hs.1)
    (sub_pos.mpr hs.2)) (sq_pos_of_pos (parameterDenominator_pos s))

/-- The compact height parameter decreases on both
exterior branches. -/
theorem deriv_connectingOrbitCompactHeight_neg {a b s : ℝ} (hab : a < b)
    (hs : s < 0 ∨ 1 < s) : deriv (connectingOrbitCompactHeight a b) s < 0 := by
  rw [deriv_connectingOrbitCompactHeight_formula]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (parameterDenominator_pos s))
  have hGap : 0 < 2 * (b - a) := mul_pos two_pos (sub_pos.mpr hab)
  rcases hs with hs | hs
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hGap hs) (sub_pos.mpr (hs.trans zero_lt_one))
  · exact mul_neg_of_pos_of_neg (mul_pos hGap (zero_lt_one.trans hs)) (sub_neg.mpr hs)

/-- The two critical parameters of the longitudinal
profile are exactly zero and one. -/
theorem deriv_connectingOrbitCompactHeight_eq_zero_iff {a b : ℝ} (hab : a < b) (s : ℝ) :
    deriv (connectingOrbitCompactHeight a b) s = 0 ↔ s = 0 ∨ s = 1 := by
  rw [deriv_connectingOrbitCompactHeight_formula, div_eq_zero_iff]
  have hden : parameterDenominator s ^ 2 ≠ 0 := pow_ne_zero 2 (parameterDenominator_pos s).ne'
  simp only [hden, or_false, mul_eq_zero, two_ne_zero, sub_ne_zero.mpr hab.ne',
    false_or, sub_eq_zero, eq_comm (a := (1 : ℝ))]

/-- The compact height parameter is strictly increasing
along the closed orbit interval, including its endpoints. -/
theorem strictMonoOn_connectingOrbitCompactHeight {a b : ℝ} (hab : a < b) :
    StrictMonoOn (connectingOrbitCompactHeight a b) (Icc (0 : ℝ) 1) := by
  have hDiff := (contDiff_connectingOrbitCompactHeight hab.le).differentiable (by simp)
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hDiff.continuous.continuousOn
  intro s hs
  rw [interior_Icc] at hs
  exact deriv_connectingOrbitCompactHeight_pos hab hs

/-- The initial radial coordinate has a nonzero derivative
at the endpoint. -/
theorem hasDerivAt_connectingOrbitInitialRadius_zero (a b : ℝ) :
    HasDerivAt (connectingOrbitInitialRadius a b) (Real.sqrt (b - a)) 0 := by
  let g (s : ℝ) := Real.sqrt (parameterDenominator s)
  have hD : ContDiff ℝ ∞ parameterDenominator :=
    (contDiff_id.pow 2).add ((contDiff_const.sub contDiff_id).pow 2)
  have hg : ContDiff ℝ ∞ g := hD.sqrt (fun s => (parameterDenominator_pos s).ne')
  have hg₀ : g 0 = 1 := by norm_num [g, parameterDenominator]
  have hDg := (hg.differentiable (by simp) 0).hasDerivAt
  have hNum := (hasDerivAt_id (0 : ℝ)).const_mul (Real.sqrt (b - a))
  have hgPos : g 0 ≠ 0 := by rw [hg₀]; exact one_ne_zero
  have h := hNum.div hDg hgPos
  change HasDerivAt (connectingOrbitInitialRadius a b)
    ((Real.sqrt (b - a) * 1 * g 0 - Real.sqrt (b - a) * 0 * deriv g 0) / g 0 ^ 2) 0 at h
  simpa only [hg₀, mul_one, mul_zero, zero_mul, sub_zero, one_pow, div_one] using h

/-- The terminal radial coordinate has a nonzero derivative
at the endpoint. -/
theorem hasDerivAt_connectingOrbitTerminalRadius_one (a b : ℝ) :
    HasDerivAt (connectingOrbitTerminalRadius a b) (-Real.sqrt (b - a)) 1 := by
  have hInc : HasDerivAt (fun s : ℝ => 1 - s) (-1) 1 := (hasDerivAt_id 1).const_sub 1
  have hAt : HasDerivAt (connectingOrbitInitialRadius a b) (Real.sqrt (b - a)) (1 - 1) := by
    rw [sub_self]
    exact hasDerivAt_connectingOrbitInitialRadius_zero a b
  have h := hAt.comp 1 hInc
  change HasDerivAt (connectingOrbitTerminalRadius a b) (Real.sqrt (b - a) * (-1)) 1 at h
  simpa only [mul_neg_one] using h

end

end Uniruledness.AbelianCover

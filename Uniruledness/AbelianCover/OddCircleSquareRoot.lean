import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Odd circle transitions do not have continuous square roots
-/

namespace Uniruledness.AbelianCover

/-- An odd integral circle transition has no continuous period-one
complex square root. -/
theorem no_continuous_periodic_squareRoot_odd (n : ℤ) (hn : Odd n) :
    ¬ ∃ f : ℝ → ℂ, Continuous f ∧ Function.Periodic f 1 ∧
      ∀ t : ℝ, f t ^ 2 = Complex.exp ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * t) := by
  rintro ⟨f, hf, hp, hsq⟩
  let c : ℂ := (Real.pi : ℂ) * Complex.I
  let g (t : ℝ) := f t * Complex.exp (-(n : ℂ) * c * t)
  have hg : Continuous g := by unfold g; fun_prop
  have hgSq (t : ℝ) : g t ^ 2 = 1 := by
    change (f t * Complex.exp (-(n : ℂ) * c * t)) ^ 2 = 1
    rw [mul_pow, hsq, pow_two, ← Complex.exp_add, ← Complex.exp_add]
    rw [show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * t +
        (-(n : ℂ) * c * t + -(n : ℂ) * c * t) = 0 by dsimp [c]; ring, Complex.exp_zero]
  have hSign (t : ℝ) : g t = 1 ∨ g t = -1 := sq_eq_one_iff.mp (hgSq t)
  have hEven : ¬ Even (-n) := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := hn
    omega
  have hExp : Complex.exp (-(n : ℂ) * c) = -1 := by
    rw [← Int.cast_neg, Complex.exp_int_mul, show Complex.exp c = -1 from Complex.exp_pi_mul_I,
      neg_one_zpow_eq_ite, if_neg hEven]
  have hZero : g 0 = f 0 := by simp [g]
  have hOne : g 1 = -g 0 := by
    have hPeriod : f 1 = f 0 := by simpa using hp 0
    change f 1 * Complex.exp (-(n : ℂ) * c * (1 : ℝ)) = -g 0
    rw [Complex.ofReal_one, mul_one, hExp, hPeriod, hZero, mul_neg, mul_one]
  let u (t : ℝ) := (g t).re
  have hu : Continuous u := Complex.continuous_re.comp hg
  have huSign (t : ℝ) : u t = 1 ∨ u t = -1 := by
    rcases hSign t with h | h
    · left; simp [u, h]
    · right; simp [u, h]
  have huRel : u 1 = -u 0 := by simp [u, hOne]
  have hMid : (0 : ℝ) ∈ u '' Set.Icc (0 : ℝ) 1 := by
    rcases huSign 0 with h | h
    · exact intermediate_value_Icc' zero_le_one hu.continuousOn (by simp [huRel, h])
    · exact intermediate_value_Icc zero_le_one hu.continuousOn (by simp [huRel, h])
  obtain ⟨t, _, ht⟩ := hMid
  rcases huSign t with h | h <;> linarith

end Uniruledness.AbelianCover

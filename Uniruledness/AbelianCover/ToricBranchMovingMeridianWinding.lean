import Uniruledness.AbelianCover.PuncturedComplexDiskAngleLift
import Uniruledness.AbelianCover.ToricBranchMovingMeridianTransport

/-!
# The branch winding of an isolated moving meridian
-/

namespace Uniruledness.AbelianCover

open unitInterval

noncomputable section

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A moving meridian circle winds positively once about its puncture
and has zero winding about every other puncture of the same fiber. -/
theorem toricBranchMovingMeridianCircle_argument_lift (i k : Fin 4) (p : ToricBranchMeridianParameters i) :
    ∃ F : C(I, ℝ),
      (∀ t, Complex.exp ((F t : ℂ) * Complex.I) =
        toricBranchMovingMeridianBranchValue k (toricBranchMovingMeridianCircle i (p, t)) /
          (‖toricBranchMovingMeridianBranchValue k (toricBranchMovingMeridianCircle i (p, t))‖ : ℂ)) ∧
      F 1 - F 0 = if k = i then 2 * Real.pi else 0 := by
  by_cases hk : k = i
  · subst k
    let F : C(I, ℝ) := ⟨fun t => -Real.pi / 2 + 2 * Real.pi * (t : ℝ), by fun_prop⟩
    refine ⟨F, ?_, ?_⟩
    · intro t
      rw [toricBranchMovingMeridianCircle_branchValue_radius,
        toricBranchMovingMeridianCircle_branchValue_eq, sub_self, Complex.ofReal_zero, zero_sub]
      change Complex.exp (((-Real.pi / 2 + 2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) = _
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have hI : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
        push_cast
        exact Complex.exp_neg_pi_div_two_mul_I
      rw [hI]
      have hR : (p.val.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.property.1.ne'
      field_simp [hR] <;> ring
    · simp [F] <;> ring
  · rw [if_neg hk]
    let f := toricBranchMovingMeridianBranchValue k
    let q := toricBranchMovingMeridianCirclePath i p
    change ∃ F : C(I, ℝ), (∀ t, Complex.exp ((F t : ℂ) * Complex.I) =
      f (q t) / (‖f (q t)‖ : ℂ)) ∧ F 1 - F 0 = 0
    apply argument_lift_of_verticalHalfPlane_loop f q
    let d := toricBranchArrangementRealPuncture i p.val.1 - toricBranchArrangementRealPuncture k p.val.1
    have hSep : p.val.2 < |d| := p.property.2 k hk
    have he (t : I) : (f (q t)).re =
        (toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (p, t))).re + d := by
      change (toricBranchMovingMeridianBranchValue k (toricBranchMovingMeridianCircle i (p, t))).re = _
      rw [toricBranchMovingMeridianCircle_branchValue_eq,
        toricBranchMovingMeridianCircle_branchValue_eq]
      simp only [Complex.sub_re, Complex.ofReal_re, sub_self]
      change d - _ = 0 - _ + d
      ring
    have hb (t : I) :
        |(toricBranchMovingMeridianBranchValue i (toricBranchMovingMeridianCircle i (p, t))).re| ≤ p.val.2 := by
      rw [← toricBranchMovingMeridianCircle_branchValue_radius i p t]
      exact Complex.abs_re_le_norm _
    by_cases hd : 0 ≤ d
    · left
      intro t
      rw [he]
      rw [abs_of_nonneg hd] at hSep
      have ht := (abs_le.mp (hb t)).1
      linarith
    · right
      intro t
      rw [he]
      rw [abs_of_nonpos (le_of_not_ge hd)] at hSep
      have ht := (abs_le.mp (hb t)).2
      linarith

end

end Uniruledness.AbelianCover

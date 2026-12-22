import Uniruledness.AbelianCover.SlowSmoothTransition

/-! A compact longitudinal perturbation of the identity
inserts exactly the two critical points of a cubic profile. -/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 4900000 in
/-- In an interval of radius `ε` one can replace the
identity by a cubic near its center. Outside that interval
the height is unchanged, and the perturbation is at most
twice the radius. -/
theorem exists_compact_cubic_birth_profile {ε τ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hτ : 0 < τ) (hτSmall : τ < (ε / 2)^2) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧
      (∀ t ∉ Icc (-ε) ε, β t = 0) ∧
      (∀ t, |β t| ≤ 2 * ε) ∧
      (∀ t ∈ Ioo (-(ε / 2)) (ε / 2), t + β t = t^3 / 3 - τ * t) ∧
      (∀ t, 1 + deriv β t = 0 ↔ t^2 = τ) := by
  let k := 4 / (3 * ε^2)
  let s (t : ℝ) := k * t^2 - 1 / 3
  let w (t : ℝ) := 1 - Real.smoothTransition (s t)
  let P (t : ℝ) := t * (t^2 / 3 - (τ + 1))
  let β (t : ℝ) := w t * P t
  have hk : 0 < k := div_pos (by norm_num) (mul_pos (by norm_num) (sq_pos_of_pos hε))
  have hkε : k * ε^2 = 4 / 3 := by dsimp [k]; field_simp
  have hs : ContDiff ℝ ∞ s :=
    (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const
  have hw : ContDiff ℝ ∞ w := contDiff_const.sub (Real.smoothTransition.contDiff.comp hs)
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.mul (((contDiff_id.pow 2).div_const 3).sub contDiff_const)
  have hw01 (t : ℝ) : w t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hNear (t : ℝ) (ht : t ∈ Ioo (-(ε / 2)) (ε / 2)) : w t = 1 := by
    have hAbs : |t| < ε / 2 := abs_lt.mpr ht
    have hSquare : t^2 ≤ ε^2 / 4 := by
      have he := (sq_le_sq₀ (abs_nonneg t) (half_pos hε).le).mpr hAbs.le
      rw [sq_abs] at he
      nlinarith
    have he : s t ≤ 0 := by
      dsimp [s]
      linarith [mul_le_mul_of_nonneg_left hSquare hk.le]
    change 1 - Real.smoothTransition (s t) = 1
    rw [Real.smoothTransition.zero_of_nonpos he, sub_zero]
  have hOffW (t : ℝ) (ht : t ∉ Icc (-ε) ε) : w t = 0 := by
    have hAbs : ε < |t| := lt_of_not_ge fun he => ht (abs_le.mp he)
    have hSq : ε^2 ≤ t^2 := by nlinarith [sq_abs t, sq_nonneg (|t| - ε)]
    have he : 1 ≤ s t := by
      dsimp [s]
      linarith [mul_le_mul_of_nonneg_left hSq hk.le]
    change 1 - Real.smoothTransition (s t) = 0
    rw [Real.smoothTransition.one_of_one_le he, sub_self]
  have hOff (t : ℝ) (ht : t ∉ Icc (-ε) ε) : β t = 0 := by simp [β, hOffW t ht]
  have hτ₁ : τ ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hFactor (t : ℝ) (ht : t ∈ Icc (-ε) ε) :
      0 ≤ τ + 1 - t^2 / 3 ∧ τ + 1 - t^2 / 3 ≤ 2 := by
    have hAbs : |t| ≤ ε := abs_le.mpr ht
    have hSq : t^2 ≤ 1 := by
      have he := hAbs.trans hε₁
      nlinarith [sq_abs t, mul_nonneg (abs_nonneg t) (sub_nonneg.mpr he)]
    constructor <;> nlinarith [sq_nonneg t]
  have hSmall (t : ℝ) : |β t| ≤ 2 * ε := by
    by_cases ht : t ∈ Icc (-ε) ε
    · have hAbs : |t| ≤ ε := abs_le.mpr ht
      have hF := hFactor t ht
      have hP' : |P t| ≤ 2 * ε := by
        change |t * (t^2 / 3 - (τ + 1))| ≤ 2 * ε
        rw [abs_mul, abs_of_nonpos (by linarith [hF.1] : t^2 / 3 - (τ + 1) ≤ 0)]
        exact (mul_le_mul hAbs (by linarith [hF.2]) (by linarith [hF.1]) hε.le).trans_eq (mul_comm _ _)
      change |w t * P t| ≤ 2 * ε
      rw [abs_mul, abs_of_nonneg (hw01 t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw01 t).2).trans hP'
    · rw [hOff t ht, abs_zero]
      positivity
  have hFormula (t : ℝ) (ht : t ∈ Ioo (-(ε / 2)) (ε / 2)) :
      t + β t = t^3 / 3 - τ * t := by
    simp only [β, hNear t ht, one_mul, P]
    ring
  refine ⟨β, hw.mul hP, hOff, hSmall, hFormula, fun t => ?_⟩
  by_cases hIn : t ∈ Ioo (-(ε / 2)) (ε / 2)
  · have he : β =ᶠ[𝓝 t] fun u => u^3 / 3 - τ * u - u :=
      (isOpen_Ioo.eventually_mem hIn).mono fun u hu => by linarith [hFormula u hu]
    have hPoly := (((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_id t).const_mul τ)).sub
      (hasDerivAt_id t)
    change HasDerivAt (fun u : ℝ => u^3 / 3 - τ * u - u) _ t at hPoly
    have hp' : HasDerivAt (fun u : ℝ => u^3 / 3 - τ * u - u) (t^2 - τ - 1) t := by
      convert hPoly using 1 <;> norm_num <;> ring
    rw [he.deriv_eq, hp'.deriv]
    constructor <;> intro h <;> linarith
  · have hτT : τ < t^2 := by
      have hAbs : ε / 2 ≤ |t| := le_of_not_gt fun he => hIn (abs_lt.mp he)
      have hSq : (ε / 2)^2 ≤ t^2 := by nlinarith [sq_abs t, sq_nonneg (|t| - ε / 2)]
      exact hτSmall.trans_le hSq
    refine ⟨fun he => ?_, fun he => (hτT.ne he.symm).elim⟩
    by_cases ht : t ∈ Icc (-ε) ε
    · have hDerS : HasDerivAt s (k * (2 * t)) t := by
        simpa [s] using (((hasDerivAt_pow 2 t).const_mul k).sub_const (1 / 3))
      have hDerW : HasDerivAt w (-(deriv Real.smoothTransition (s t) * (k * (2 * t)))) t :=
        ((((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable (by simp) (s t)).hasDerivAt.comp t hDerS).const_sub 1)
      have hDerP : HasDerivAt P (t^2 - (τ + 1)) t := by
        have h' := (hasDerivAt_id t).mul (((hasDerivAt_pow 2 t).div_const 3).sub_const (τ + 1))
        change HasDerivAt P _ t at h'
        convert h' using 1 <;> norm_num <;> ring
      have hβ' : deriv β t = _ := (hDerW.mul hDerP).deriv
      have hDerNonneg : 0 ≤ deriv Real.smoothTransition (s t) :=
        Real.smoothTransition.monotone.deriv_nonneg
      have hCross : 0 ≤ -(deriv Real.smoothTransition (s t) * (k * (2 * t))) * P t := by
        have hF := (hFactor t ht).1
        have hProd := mul_nonneg (mul_nonneg (mul_nonneg hDerNonneg hk.le)
          (by positivity : (0 : ℝ) ≤ 2 * t^2)) hF
        convert hProd using 1
        dsimp [P]
        ring
      have hL : 0 < 1 - w t + w t * (t^2 - τ) := by
        by_cases h0 : w t = 0
        · rw [h0]; norm_num
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hw01 t).2)
            (mul_pos ((hw01 t).1.lt_of_ne (Ne.symm h0)) (sub_pos.mpr hτT))
      rw [hβ'] at he
      nlinarith
    · have he' : β =ᶠ[𝓝 t] fun _ => 0 :=
        (isClosed_Icc.isOpen_compl.eventually_mem ht).mono hOff
      rw [he'.deriv_eq, deriv_const, add_zero] at he
      exact (one_ne_zero he).elim

end

end Uniruledness.AbelianCover

import Uniruledness.AbelianCover.QuadraticMorseSurgery

/-! A radial transverse cutoff can change the longitudinal
profile without creating critical points off the axis. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared transverse radius controls the cutoff. -/
def morseTransverseRadiusSq (w : E × V) : ℝ := ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2

theorem contDiff_morseTransverseRadiusSq :
    ContDiff ℝ ∞ (morseTransverseRadiusSq (E := E) (V := V)) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

/-- Modify the longitudinal profile by a radial cutoff in
the transverse variables. -/
def modifiedSeparableMorseHeight (h β χ : ℝ → ℝ) (z : ℝ × (E × V)) : ℝ :=
  h z.1 + quadraticMorseFunction z.2 + β z.1 * χ (morseTransverseRadiusSq z.2)

theorem contDiff_modifiedSeparableMorseHeight
    {h β χ : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hβ : ContDiff ℝ ∞ β) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (modifiedSeparableMorseHeight (E := E) (V := V) h β χ) := by
  have hQ : ContDiff ℝ ∞ (quadraticMorseFunction (E := E) (V := V)) :=
    (contDiff_snd.norm_sq ℝ).sub (contDiff_fst.norm_sq ℝ)
  exact ((hh.comp contDiff_fst).add (hQ.comp contDiff_snd)).add
    ((hβ.comp contDiff_fst).mul (hχ.comp (contDiff_morseTransverseRadiusSq.comp contDiff_snd)))

set_option maxHeartbeats 4200000 in
/-- When the occupied transverse coefficients remain nonzero,
critical points are exactly the axial critical points. -/
theorem fderiv_modifiedSeparableMorseHeight_eq_zero_iff
    {h β χ : ℝ → ℝ} (hh : Differentiable ℝ h) (hβ : Differentiable ℝ β) (hχ : Differentiable ℝ χ)
    (hχ₀ : χ 0 = 1) (z : ℝ × (E × V))
    (hNegativeCoeff : z.2.1 ≠ 0 → β z.1 * deriv χ (morseTransverseRadiusSq z.2) ≠ 1)
    (hPositiveCoeff : z.2.2 ≠ 0 → β z.1 * deriv χ (morseTransverseRadiusSq z.2) ≠ -1) :
    fderiv ℝ (modifiedSeparableMorseHeight h β χ) z = 0 ↔
      z.2 = 0 ∧ deriv h z.1 + deriv β z.1 = 0 := by
  let D := ℝ × (E × V)
  let A : D →L[ℝ] ℝ := fst ℝ ℝ (E × V)
  let B : D →L[ℝ] E := (fst ℝ E V).comp (snd ℝ ℝ (E × V))
  let C : D →L[ℝ] V := (snd ℝ E V).comp (snd ℝ ℝ (E × V))
  let BN := (2 : ℕ) • (innerSL ℝ (B z)).comp B
  let CN := (2 : ℕ) • (innerSL ℝ (C z)).comp C
  have hA₁ := (hh z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hA₂ := (hβ z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hBN : HasFDerivAt (fun w : D => ‖w.2.1‖ ^ 2) BN z :=
    (B.hasFDerivAt (x := z)).norm_sq
  have hCN : HasFDerivAt (fun w : D => ‖w.2.2‖ ^ 2) CN z :=
    (C.hasFDerivAt (x := z)).norm_sq
  have hRad := (hχ (morseTransverseRadiusSq z.2)).hasDerivAt.hasFDerivAt.comp z (hBN.add hCN)
  have hF := (hA₁.add (hCN.sub hBN)).add (hA₂.mul hRad)
  have hEval (w : D) : fderiv ℝ (modifiedSeparableMorseHeight h β χ) z w =
      (deriv h z.1 + deriv β z.1 * χ (morseTransverseRadiusSq z.2)) * w.1 +
      2 * (β z.1 * deriv χ (morseTransverseRadiusSq z.2) - 1) * ⟪z.2.1, w.2.1⟫_ℝ +
      2 * (1 + β z.1 * deriv χ (morseTransverseRadiusSq z.2)) * ⟪z.2.2, w.2.2⟫_ℝ := by
    have hEq := congrArg (fun L : D →L[ℝ] ℝ => L w) hF.fderiv
    change fderiv ℝ (modifiedSeparableMorseHeight h β χ) z w = _ at hEq
    rw [hEq]
    simp only [BN, CN, A, B, C, two_nsmul, add_apply, sub_apply, comp_apply, smul_apply,
      innerSL_apply_apply, toSpanSingleton_apply, smul_eq_mul, coe_fst', coe_snd', Function.comp_apply]
    change w.1 * deriv h z.1 +
      ((⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ) - (⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ)) +
      (β z.1 * (((⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ) +
        (⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ)) * deriv χ (morseTransverseRadiusSq z.2)) +
        χ (morseTransverseRadiusSq z.2) * (w.1 * deriv β z.1)) = _
    ring
  refine ⟨?_, ?_⟩
  · intro hZero
    have hNegative := congrArg (fun L : D →L[ℝ] ℝ => L (0, (z.2.1, 0))) hZero
    have hPositive := congrArg (fun L : D →L[ℝ] ℝ => L (0, (0, z.2.2))) hZero
    change fderiv ℝ (modifiedSeparableMorseHeight h β χ) z (0, (z.2.1, 0)) = 0 at hNegative
    change fderiv ℝ (modifiedSeparableMorseHeight h β χ) z (0, (0, z.2.2)) = 0 at hPositive
    simp only [hEval, mul_zero, zero_add, inner_zero_right, add_zero] at hNegative hPositive
    have hN : z.2.1 = 0 := by
      by_contra hn
      refine hNegativeCoeff hn ?_
      have he := (mul_eq_zero.mp hNegative).resolve_right (fun h => hn (inner_self_eq_zero.mp h))
      linarith
    have hP : z.2.2 = 0 := by
      by_contra hp
      refine hPositiveCoeff hp ?_
      have he := (mul_eq_zero.mp hPositive).resolve_right (fun h => hp (inner_self_eq_zero.mp h))
      linarith
    have hLong := congrArg (fun L : D →L[ℝ] ℝ => L (1, (0, 0))) hZero
    change fderiv ℝ (modifiedSeparableMorseHeight h β χ) z (1, (0, 0)) = 0 at hLong
    exact ⟨Prod.ext hN hP, by simpa [hEval, morseTransverseRadiusSq, hN, hP, hχ₀] using hLong⟩
  · rintro ⟨hz, hDer⟩
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (modifiedSeparableMorseHeight h β χ) z w = 0
    simp only [hEval, hz, Prod.fst_zero, Prod.snd_zero, inner_zero_left, mul_zero, add_zero]
    have hZero : morseTransverseRadiusSq (0 : E × V) = 0 := by simp [morseTransverseRadiusSq]
    rw [hZero, hχ₀, mul_one, hDer, zero_mul]

/-- Nonzero axial and occupied transverse coefficients imply
that the longitudinal perturbation is regular. -/
theorem fderiv_modifiedSeparableMorseHeight_ne_zero_of_coefficients
    {h β χ : ℝ → ℝ} (hh : Differentiable ℝ h) (hβ : Differentiable ℝ β) (hχ : Differentiable ℝ χ)
    (hχ₀ : χ 0 = 1) (z : ℝ × (E × V))
    (hNegativeCoeff : z.2.1 ≠ 0 → β z.1 * deriv χ (morseTransverseRadiusSq z.2) ≠ 1)
    (hPositiveCoeff : z.2.2 ≠ 0 → β z.1 * deriv χ (morseTransverseRadiusSq z.2) ≠ -1)
    (hAxis : deriv h z.1 + deriv β z.1 ≠ 0) :
    fderiv ℝ (modifiedSeparableMorseHeight h β χ) z ≠ 0 :=
  fun he => hAxis ((fderiv_modifiedSeparableMorseHeight_eq_zero_iff hh hβ hχ hχ₀ z
    hNegativeCoeff hPositiveCoeff).mp he).2

/-- A small radial derivative preserves both transverse
coefficients of the original quadratic form. -/
theorem fderiv_modifiedSeparableMorseHeight_ne_zero
    {h β χ : ℝ → ℝ} (hh : Differentiable ℝ h) (hβ : Differentiable ℝ β) (hχ : Differentiable ℝ χ)
    (hχ₀ : χ 0 = 1) (z : ℝ × (E × V))
    (hBound : |β z.1 * deriv χ (morseTransverseRadiusSq z.2)| < 1)
    (hAxis : deriv h z.1 + deriv β z.1 ≠ 0) :
    fderiv ℝ (modifiedSeparableMorseHeight h β χ) z ≠ 0 := by
  obtain ⟨hLo, hHi⟩ := abs_lt.mp hBound
  exact fderiv_modifiedSeparableMorseHeight_ne_zero_of_coefficients hh hβ hχ hχ₀ z
    (fun _ => hHi.ne) (fun _ => hLo.ne') hAxis

end

end Uniruledness.AbelianCover

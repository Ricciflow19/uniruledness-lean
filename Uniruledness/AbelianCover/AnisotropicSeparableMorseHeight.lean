import Uniruledness.AbelianCover.SeparableHeightCancellationModel

/-! The two transverse factors may use different cutoff scales. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap
open scoped ContDiff InnerProductSpace

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The cutoff radius in a product with separate transverse scales. -/
def scaledMorseTransverseRadiusSq (a b : ℝ) (w : E × V) : ℝ :=
  a * ‖w.1‖ ^ 2 + b * ‖w.2‖ ^ 2

theorem contDiff_scaledMorseTransverseRadiusSq (a b : ℝ) :
    ContDiff ℝ ∞ (scaledMorseTransverseRadiusSq (E := E) (V := V) a b) := by
  have h₁ : ContDiff ℝ ∞ (fun w : E × V => ‖w.1‖ ^ 2) := contDiff_fst.norm_sq ℝ
  have h₂ : ContDiff ℝ ∞ (fun w : E × V => ‖w.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  exact (contDiff_const.mul h₁).add (contDiff_const.mul h₂)

/-- The profile is changed only where the scaled cutoff is supported. -/
def scaledCutoffMorseHeight (a b : ℝ) (h β χ : ℝ → ℝ) (z : ℝ × (E × V)) : ℝ :=
  h z.1 + quadraticMorseFunction z.2 + β z.1 * χ (scaledMorseTransverseRadiusSq a b z.2)

set_option maxHeartbeats 5200000 in
/-- A lowering with a decreasing cutoff automatically preserves the
positive quadratic derivative. Its regularity requires a bound only
in the negative direction. -/
theorem fderiv_scaledCutoffMorseHeight_ne_zero_of_lowering
    {a b : ℝ} (hb : 0 ≤ b) {h β χ : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hβ : Differentiable ℝ β) (hχ : Differentiable ℝ χ)
    (hχ₀ : χ 0 = 1) (z : ℝ × (E × V)) (hLower : β z.1 ≤ 0)
    (hDecrease : deriv χ (scaledMorseTransverseRadiusSq a b z.2) ≤ 0)
    (hNegative : β z.1 * deriv χ (scaledMorseTransverseRadiusSq a b z.2) * a < 1)
    (hAxis : deriv h z.1 + deriv β z.1 ≠ 0) :
    fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z ≠ 0 := by
  let D := ℝ × (E × V)
  let A : D →L[ℝ] ℝ := fst ℝ ℝ (E × V)
  let B : D →L[ℝ] E := (fst ℝ E V).comp (snd ℝ ℝ (E × V))
  let C : D →L[ℝ] V := (snd ℝ E V).comp (snd ℝ ℝ (E × V))
  let BN := (2 : ℕ) • (innerSL ℝ (B z)).comp B
  let CN := (2 : ℕ) • (innerSL ℝ (C z)).comp C
  have hH := (hh z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hDelta := (hβ z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hBN : HasFDerivAt (fun w : D => ‖w.2.1‖ ^ 2) BN z := (B.hasFDerivAt (x := z)).norm_sq
  have hCN : HasFDerivAt (fun w : D => ‖w.2.2‖ ^ 2) CN z := (C.hasFDerivAt (x := z)).norm_sq
  let r := scaledMorseTransverseRadiusSq a b z.2
  have hRad := (hχ r).hasDerivAt.hasFDerivAt.comp z ((hBN.const_mul a).add (hCN.const_mul b))
  have hF := (hH.add (hCN.sub hBN)).add (hDelta.mul hRad)
  have hEval (w : D) : fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z w =
      (deriv h z.1 + deriv β z.1 * χ r) * w.1 +
      2 * (β z.1 * deriv χ r * a - 1) * ⟪z.2.1, w.2.1⟫_ℝ +
      2 * (1 + β z.1 * deriv χ r * b) * ⟪z.2.2, w.2.2⟫_ℝ := by
    have hEq := congrArg (fun L : D →L[ℝ] ℝ => L w) hF.fderiv
    change fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z w = _ at hEq
    rw [hEq]
    simp only [BN, CN, A, B, C, two_nsmul, add_apply, sub_apply, comp_apply, smul_apply,
      innerSL_apply_apply, toSpanSingleton_apply, smul_eq_mul, coe_fst', coe_snd', Function.comp_apply]
    change w.1 * deriv h z.1 +
      ((⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ) - (⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ)) +
      (β z.1 * ((a * (⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ) +
        b * (⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ)) * deriv χ r) +
        χ r * (w.1 * deriv β z.1)) = _
    ring
  intro hZero
  have hNeg := congrArg (fun L : D →L[ℝ] ℝ => L (0, (z.2.1, 0))) hZero
  have hPos := congrArg (fun L : D →L[ℝ] ℝ => L (0, (0, z.2.2))) hZero
  change fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z (0, (z.2.1, 0)) = 0 at hNeg
  change fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z (0, (0, z.2.2)) = 0 at hPos
  simp only [hEval, mul_zero, zero_add, inner_zero_right, add_zero] at hNeg hPos
  have hN' : ⟪z.2.1, z.2.1⟫_ℝ = 0 :=
    (mul_eq_zero.mp hNeg).resolve_left (by dsimp only [r]; linarith)
  have hN : z.2.1 = 0 := inner_self_eq_zero.mp hN'
  have hNonneg : 0 ≤ β z.1 * deriv χ r * b :=
    mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hLower hDecrease) hb
  have hP' : ⟪z.2.2, z.2.2⟫_ℝ = 0 :=
    (mul_eq_zero.mp hPos).resolve_left (by linarith)
  have hP : z.2.2 = 0 := inner_self_eq_zero.mp hP'
  have hLong := congrArg (fun L : D →L[ℝ] ℝ => L (1, (0, 0))) hZero
  change fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z (1, (0, 0)) = 0 at hLong
  exact hAxis (by simpa [hEval, r, scaledMorseTransverseRadiusSq, hN, hP, hχ₀] using hLong)

end

end Uniruledness.AbelianCover

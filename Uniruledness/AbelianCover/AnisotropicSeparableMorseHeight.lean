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

/-- Scale each transverse direction by a smooth function of the axial coordinate. -/
def variableCutoffMorseHeight (a b h β χ : ℝ → ℝ) (z : ℝ × (E × V)) : ℝ :=
  scaledCutoffMorseHeight (a z.1) (b z.1) h β χ z

theorem contDiff_variableMorseTransverseRadiusSq
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun z : ℝ × (E × V) => scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2) :=
  ((ha.comp contDiff_fst).mul ((contDiff_fst.comp contDiff_snd).norm_sq ℝ)).add
    ((hb.comp contDiff_fst).mul ((contDiff_snd.comp contDiff_snd).norm_sq ℝ))

set_option maxHeartbeats 6500000 in
/-- Variation of the transverse scales contributes to the longitudinal
derivative only away from the axis. The transverse coefficients therefore
still suffice to force any critical point onto the axis. -/
theorem fderiv_variableCutoffMorseHeight_ne_zero
    {a b h β χ : ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hh : Differentiable ℝ h) (hβ : Differentiable ℝ β) (hχ : Differentiable ℝ χ)
    (hχ₀ : χ 0 = 1) (z : ℝ × (E × V))
    (hNegative : β z.1 * deriv χ (scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2) * a z.1 < 1)
    (hPositive : -1 < β z.1 * deriv χ (scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2) * b z.1)
    (hAxis : deriv h z.1 + deriv β z.1 ≠ 0) :
    fderiv ℝ (variableCutoffMorseHeight a b h β χ) z ≠ 0 := by
  let D := ℝ × (E × V)
  let A : D →L[ℝ] ℝ := fst ℝ ℝ (E × V)
  let B : D →L[ℝ] E := (fst ℝ E V).comp (snd ℝ ℝ (E × V))
  let C : D →L[ℝ] V := (snd ℝ E V).comp (snd ℝ ℝ (E × V))
  let BN := (2 : ℕ) • (innerSL ℝ (B z)).comp B
  let CN := (2 : ℕ) • (innerSL ℝ (C z)).comp C
  have hA := (ha z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hB := (hb z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hH := (hh z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hDelta := (hβ z.1).hasDerivAt.hasFDerivAt.comp z A.hasFDerivAt
  have hBN : HasFDerivAt (fun w : D => ‖w.2.1‖ ^ 2) BN z := (B.hasFDerivAt (x := z)).norm_sq
  have hCN : HasFDerivAt (fun w : D => ‖w.2.2‖ ^ 2) CN z := (C.hasFDerivAt (x := z)).norm_sq
  let r := scaledMorseTransverseRadiusSq (a z.1) (b z.1) z.2
  have hRad := (hχ r).hasDerivAt.hasFDerivAt.comp z ((hA.mul hBN).add (hB.mul hCN))
  have hF := (hH.add (hCN.sub hBN)).add (hDelta.mul hRad)
  have hEval (w : D) : fderiv ℝ (variableCutoffMorseHeight a b h β χ) z w =
      (deriv h z.1 + deriv β z.1 * χ r +
        β z.1 * deriv χ r * (deriv a z.1 * ‖z.2.1‖ ^ 2 + deriv b z.1 * ‖z.2.2‖ ^ 2)) * w.1 +
      2 * (β z.1 * deriv χ r * a z.1 - 1) * ⟪z.2.1, w.2.1⟫_ℝ +
      2 * (1 + β z.1 * deriv χ r * b z.1) * ⟪z.2.2, w.2.2⟫_ℝ := by
    have hEq := congrArg (fun L : D →L[ℝ] ℝ => L w) hF.fderiv
    change fderiv ℝ (variableCutoffMorseHeight a b h β χ) z w = _ at hEq
    rw [hEq]
    simp only [BN, CN, A, B, C, two_nsmul, add_apply, sub_apply, comp_apply, smul_apply,
      innerSL_apply_apply, toSpanSingleton_apply, smul_eq_mul, coe_fst', coe_snd', Function.comp_apply]
    change w.1 * deriv h z.1 +
      ((⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ) - (⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ)) +
      (β z.1 * (((a z.1 * (⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ) + ‖z.2.1‖ ^ 2 * (w.1 * deriv a z.1)) +
        (b z.1 * (⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ) + ‖z.2.2‖ ^ 2 * (w.1 * deriv b z.1))) *
        deriv χ r) + χ r * (w.1 * deriv β z.1)) = _
    ring
  intro hZero
  have hNeg := congrArg (fun L : D →L[ℝ] ℝ => L (0, (z.2.1, 0))) hZero
  have hPos := congrArg (fun L : D →L[ℝ] ℝ => L (0, (0, z.2.2))) hZero
  change fderiv ℝ (variableCutoffMorseHeight a b h β χ) z (0, (z.2.1, 0)) = 0 at hNeg
  change fderiv ℝ (variableCutoffMorseHeight a b h β χ) z (0, (0, z.2.2)) = 0 at hPos
  simp only [hEval, mul_zero, zero_add, inner_zero_right, add_zero] at hNeg hPos
  have hN : z.2.1 = 0 := inner_self_eq_zero.mp
    ((mul_eq_zero.mp hNeg).resolve_left (by dsimp only [r]; linarith))
  have hP : z.2.2 = 0 := inner_self_eq_zero.mp
    ((mul_eq_zero.mp hPos).resolve_left (by dsimp only [r]; linarith))
  have hLong := congrArg (fun L : D →L[ℝ] ℝ => L (1, (0, 0))) hZero
  change fderiv ℝ (variableCutoffMorseHeight a b h β χ) z (1, (0, 0)) = 0 at hLong
  exact hAxis (by simpa [hEval, r, scaledMorseTransverseRadiusSq, hN, hP, hχ₀] using hLong)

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
    fderiv ℝ (scaledCutoffMorseHeight a b h β χ) z ≠ 0 :=
  fderiv_variableCutoffMorseHeight_ne_zero (a := fun _ => a) (b := fun _ => b)
    (differentiable_const _) (differentiable_const _) hh hβ hχ hχ₀ z hNegative
    ((by norm_num : (-1 : ℝ) < 0).trans_le (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hLower hDecrease) hb))
    hAxis

end

end Uniruledness.AbelianCover

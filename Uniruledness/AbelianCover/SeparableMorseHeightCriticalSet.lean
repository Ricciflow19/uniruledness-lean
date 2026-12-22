import Uniruledness.AbelianCover.SeparableHeightCancellationModel

/-! A separable Morse height is critical exactly at the
critical parameters of its longitudinal profile on the
transverse zero section. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

set_option maxHeartbeats 3900000 in
/-- The differential of a longitudinal profile plus a
nondegenerate transverse quadratic height splits in the
three coordinate directions. -/
theorem fderiv_separable_morse_height_apply
    {h : ℝ → ℝ} (hh : Differentiable ℝ h) (z w : ℝ × (E × V)) :
    fderiv ℝ (fun z : ℝ × (E × V) => h z.1 + quadraticMorseFunction z.2) z w =
      deriv h z.1 * w.1 + 2 * ⟪z.2.2, w.2.2⟫_ℝ - 2 * ⟪z.2.1, w.2.1⟫_ℝ := by
  let L := fst ℝ ℝ (E × V)
  let A := (fst ℝ E V).comp (snd ℝ ℝ (E × V))
  let B := (snd ℝ E V).comp (snd ℝ ℝ (E × V))
  have hL := (hh z.1).hasDerivAt.hasFDerivAt.comp z L.hasFDerivAt
  have hA := (A.hasFDerivAt (x := z)).norm_sq
  have hB := (B.hasFDerivAt (x := z)).norm_sq
  have he := congrArg (fun D : (ℝ × (E × V)) →L[ℝ] ℝ => D w) (hL.add (hB.sub hA)).fderiv
  change fderiv ℝ (fun z : ℝ × (E × V) => h z.1 + quadraticMorseFunction z.2) z w = _ at he
  rw [he]
  simp only [L, A, B, add_apply, sub_apply, comp_apply, coe_fst', coe_snd', toSpanSingleton_apply,
    smul_eq_mul, two_nsmul, innerSL_apply_apply]
  change w.1 * deriv h z.1 + (⟪z.2.2, w.2.2⟫_ℝ + ⟪z.2.2, w.2.2⟫_ℝ -
    (⟪z.2.1, w.2.1⟫_ℝ + ⟪z.2.1, w.2.1⟫_ℝ)) = _
  ring

/-- The longitudinal and transverse critical equations
are independent. -/
theorem fderiv_separable_morse_height_eq_zero_iff
    {h : ℝ → ℝ} (hh : Differentiable ℝ h) (z : ℝ × (E × V)) :
    fderiv ℝ (fun z : ℝ × (E × V) => h z.1 + quadraticMorseFunction z.2) z = 0 ↔
      deriv h z.1 = 0 ∧ z.2 = 0 := by
  constructor
  · intro he
    let D := fderiv ℝ (fun z : ℝ × (E × V) => h z.1 + quadraticMorseFunction z.2) z
    have hH : D (1, (0, 0)) = 0 := congrArg (fun L => L (1, (0, 0))) he
    have hE : D (0, (z.2.1, 0)) = 0 := congrArg (fun L => L (0, (z.2.1, 0))) he
    have hV : D (0, (0, z.2.2)) = 0 := congrArg (fun L => L (0, (0, z.2.2))) he
    simp only [D, fderiv_separable_morse_height_apply hh, mul_one, mul_zero, inner_zero_right,
      add_zero, zero_add, sub_zero, zero_sub, neg_eq_zero] at hH hE hV
    exact ⟨hH, Prod.ext
      (inner_self_eq_zero.mp ((mul_eq_zero.mp hE).resolve_left two_ne_zero))
      (inner_self_eq_zero.mp ((mul_eq_zero.mp hV).resolve_left two_ne_zero))⟩
  · rintro ⟨hH, hZ⟩
    apply ContinuousLinearMap.ext
    intro w
    rw [fderiv_separable_morse_height_apply hh, hH, hZ]
    simp

end

end Uniruledness.AbelianCover

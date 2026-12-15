import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Prod

/-! Affine perturbations have independent parameters for two distinct
values and for a value and a nonzero directional derivative. -/

namespace Uniruledness.AbelianCover

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

noncomputable section

variable {V E : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_functional_eq_one {v : V} (hv : v ≠ 0) :
    ∃ l : V →L[ℝ] ℝ, l v = 1 := by
  have h : ⟪v, v⟫_ℝ ≠ 0 := fun hz => hv (inner_self_eq_zero.mp hz)
  refine ⟨(⟪v, v⟫_ℝ)⁻¹ • innerSL ℝ v, ?_⟩
  rw [smul_apply, innerSL_apply_apply, smul_eq_mul, inv_mul_cancel₀ h]

/-- An affine perturbation can assign any two prescribed values to any
two distinct input points. -/
theorem exists_affinePerturbation_two_values {a b : V} (hab : a ≠ b) (u v : E) :
    ∃ A : (V × ℝ) →L[ℝ] E, A (a, 1) = u ∧ A (b, 1) = v := by
  obtain ⟨l, hl⟩ := exists_functional_eq_one (sub_ne_zero.mpr hab)
  rw [map_sub] at hl
  let t := snd ℝ V ℝ
  let L := l.comp (fst ℝ V ℝ) - l b • t
  refine ⟨L.smulRight (u - v) + t.smulRight v, ?_, ?_⟩
  · change (l a - l b * 1) • (u - v) + (1 : ℝ) • v = u
    rw [mul_one, hl, one_smul, one_smul, sub_add_cancel]
  · change (l b - l b * 1) • (u - v) + (1 : ℝ) • v = v
    rw [mul_one, sub_self, zero_smul, one_smul, zero_add]

/-- An affine perturbation can assign a value at an input point and an
independent value on a prescribed nonzero tangent direction. -/
theorem exists_affinePerturbation_value_direction (a : V) {w : V} (hw : w ≠ 0) (u v : E) :
    ∃ A : (V × ℝ) →L[ℝ] E, A (a, 1) = u ∧ A (w, 0) = v := by
  obtain ⟨l, hl⟩ := exists_functional_eq_one hw
  let t := snd ℝ V ℝ
  let L := l.comp (fst ℝ V ℝ) - l a • t
  refine ⟨t.smulRight u + L.smulRight v, ?_, ?_⟩
  · change (1 : ℝ) • u + (l a - l a * 1) • v = u
    rw [one_smul, mul_one, sub_self, zero_smul, add_zero]
  · change (0 : ℝ) • u + (l w - l a * 0) • v = v
    rw [zero_smul, mul_zero, sub_zero, hl, one_smul, zero_add]

end

end Uniruledness.AbelianCover

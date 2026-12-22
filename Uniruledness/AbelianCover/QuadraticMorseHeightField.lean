import Uniruledness.AbelianCover.QuadraticMorseRegularBand

/-! The unit-height vector field that fixes radius and angles in a Morse collar. -/

namespace Uniruledness.AbelianCover

open Metric Set
open scoped ContDiff InnerProductSpace

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The squared radius preserved by the height lift in a regular
quadratic Morse annulus. -/
def quadraticMorseSquaredRadius (w : E × V) : ℝ := ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2

/-- Increase the quadratic Morse height while keeping fixed the
squared radius and the two angular coordinates. -/
def quadraticMorseHeightField (w : E × V) : E × V :=
  (-(4 * ‖w.1‖ ^ 2)⁻¹ • w.1, (4 * ‖w.2‖ ^ 2)⁻¹ • w.2)

/-- Off the two axes the local height lift is smooth. -/
theorem quadraticMorseHeightField_contDiffOn :
    ContDiffOn ℝ ∞ (quadraticMorseHeightField (E := E) (V := V)) (quadraticMorseNonzeroDirections E V) := by
  have h1 : ContDiff ℝ ∞ (fun w : E × V => 4 * ‖w.1‖ ^ 2) := contDiff_const.mul ((contDiff_norm_sq ℝ (E := E)).comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun w : E × V => 4 * ‖w.2‖ ^ 2) := contDiff_const.mul ((contDiff_norm_sq ℝ (E := V)).comp contDiff_snd)
  have h1' : ContDiffOn ℝ ∞ (fun w : E × V => (4 * ‖w.1‖ ^ 2)⁻¹) (quadraticMorseNonzeroDirections E V) :=
    h1.contDiffOn.inv fun w hw => by
      have h : w.1 ≠ 0 := hw.1
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  have h2' : ContDiffOn ℝ ∞ (fun w : E × V => (4 * ‖w.2‖ ^ 2)⁻¹) (quadraticMorseNonzeroDirections E V) :=
    h2.contDiffOn.inv fun w hw => by
      have h : w.2 ≠ 0 := hw.2
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  exact (h1'.neg.smul contDiff_fst.contDiffOn).prodMk (h2'.smul contDiff_snd.contDiffOn)

private theorem fderiv_squaredNorm_fst (w d : E × V) :
    fderiv ℝ (fun x : E × V => ‖x.1‖ ^ 2) w d = 2 * ⟪w.1, d.1⟫_ℝ := by
  have hS : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have h :=
    (hS.differentiable one_ne_zero w.1).hasFDerivAt.comp w
      (hasFDerivAt_fst : HasFDerivAt (Prod.fst : E × V → E) (ContinuousLinearMap.fst ℝ E V) w)
  have hD := congrArg (fun L : (E × V) →L[ℝ] ℝ => L d) h.fderiv
  rw [fderiv_norm_sq_apply] at hD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', two_smul, add_apply,
    innerSL_apply_apply, two_mul] at hD ⊢
  exact hD

private theorem fderiv_squaredNorm_snd (w d : E × V) :
    fderiv ℝ (fun x : E × V => ‖x.2‖ ^ 2) w d = 2 * ⟪w.2, d.2⟫_ℝ := by
  have hS : ContDiff ℝ 1 (fun x : V => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have h :=
    (hS.differentiable one_ne_zero w.2).hasFDerivAt.comp w
      (hasFDerivAt_snd : HasFDerivAt (Prod.snd : E × V → V) (ContinuousLinearMap.snd ℝ E V) w)
  have hD := congrArg (fun L : (E × V) →L[ℝ] ℝ => L d) h.fderiv
  rw [fderiv_norm_sq_apply] at hD
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', two_smul, add_apply,
    innerSL_apply_apply, two_mul] at hD ⊢
  exact hD

/-- The nondegenerate split quadratic form has no critical point
away from its center. This includes both coordinate axes. -/
theorem quadraticMorseFunction_fderiv_ne_zero (w : E × V) (hw : w ≠ 0) :
    fderiv ℝ quadraticMorseFunction w ≠ 0 := by
  have h1 : DifferentiableAt ℝ (fun x : E × V => ‖x.1‖ ^ 2) w :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst : ContDiff ℝ 1 _).differentiable one_ne_zero w
  have h2 : DifferentiableAt ℝ (fun x : E × V => ‖x.2‖ ^ 2) w :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd : ContDiff ℝ 1 _).differentiable one_ne_zero w
  intro h
  have hEval := congrArg (fun D : (E × V) →L[ℝ] ℝ => D (-w.1, w.2)) h
  change fderiv ℝ ((fun x : E × V => ‖x.2‖ ^ 2) - (fun x : E × V => ‖x.1‖ ^ 2)) w
    (-w.1, w.2) = 0 at hEval
  rw [fderiv_sub h2 h1, sub_apply, fderiv_squaredNorm_fst, fderiv_squaredNorm_snd] at hEval
  simp only [real_inner_self_eq_norm_sq, inner_neg_right] at hEval
  have hL : ‖w.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.2‖]
  have hR : ‖w.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖w.1‖]
  exact hw (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hL)) (norm_eq_zero.mp (sq_eq_zero_iff.mp hR)))

/-- The center is the unique critical point of the split quadratic
Morse function. -/
theorem quadraticMorseFunction_fderiv_zero_iff (z : E × V) :
    fderiv ℝ quadraticMorseFunction z = 0 ↔ z = 0 := by
  refine ⟨fun h => by_contra fun hz => quadraticMorseFunction_fderiv_ne_zero z hz h, ?_⟩
  rintro rfl
  have h₁ : DifferentiableAt ℝ (fun x : E × V => ‖x.1‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst : ContDiff ℝ 1 _).differentiable one_ne_zero _
  have h₂ : DifferentiableAt ℝ (fun x : E × V => ‖x.2‖ ^ 2) 0 :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd : ContDiff ℝ 1 _).differentiable one_ne_zero _
  change fderiv ℝ ((fun x : E × V => ‖x.2‖ ^ 2) - fun x => ‖x.1‖ ^ 2) 0 = 0
  rw [fderiv_sub h₂ h₁]
  apply ContinuousLinearMap.ext
  intro v
  simp [sub_apply, fderiv_squaredNorm_fst, fderiv_squaredNorm_snd]

private theorem squaredNorm_directions (w : E × V) (hw : w ∈ quadraticMorseNonzeroDirections E V) :
    fderiv ℝ (fun x : E × V => ‖x.1‖ ^ 2) w (quadraticMorseHeightField w) = -(1 / 2 : ℝ) ∧
    fderiv ℝ (fun x : E × V => ‖x.2‖ ^ 2) w (quadraticMorseHeightField w) = (1 / 2 : ℝ) := by
  have hx : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.mpr hw.1
  have hy : ‖w.2‖ ≠ 0 := norm_ne_zero_iff.mpr hw.2
  rw [fderiv_squaredNorm_fst, fderiv_squaredNorm_snd]
  simp only [quadraticMorseHeightField, real_inner_smul_right, real_inner_self_eq_norm_sq]
  constructor <;> field_simp <;> norm_num

/-- The local regular collar vector field lifts unit height and is
tangent to every fixed radial cylinder. -/
theorem quadraticMorseHeightField_derivatives (w : E × V) (hw : w ∈ quadraticMorseNonzeroDirections E V) :
    fderiv ℝ quadraticMorseFunction w (quadraticMorseHeightField w) = 1 ∧
    fderiv ℝ quadraticMorseSquaredRadius w (quadraticMorseHeightField w) = 0 := by
  have h1 : DifferentiableAt ℝ (fun x : E × V => ‖x.1‖ ^ 2) w := by
    have h : ContDiff ℝ 1 (fun x : E × V => ‖x.1‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_fst
    exact h.differentiable one_ne_zero w
  have h2 : DifferentiableAt ℝ (fun x : E × V => ‖x.2‖ ^ 2) w := by
    have h : ContDiff ℝ 1 (fun x : E × V => ‖x.2‖ ^ 2) := (contDiff_norm_sq ℝ).comp contDiff_snd
    exact h.differentiable one_ne_zero w
  obtain ⟨hd1, hd2⟩ := squaredNorm_directions w hw
  constructor
  · change fderiv ℝ ((fun x : E × V => ‖x.2‖ ^ 2) - (fun x => ‖x.1‖ ^ 2)) w
      (quadraticMorseHeightField w) = 1
    rw [fderiv_sub h2 h1, sub_apply, hd1, hd2]
    norm_num
  · change fderiv ℝ ((fun x : E × V => ‖x.1‖ ^ 2) + (fun x => ‖x.2‖ ^ 2)) w
      (quadraticMorseHeightField w) = 0
    rw [fderiv_add h1 h2, add_apply, hd1, hd2]
    norm_num

end

end Uniruledness.AbelianCover

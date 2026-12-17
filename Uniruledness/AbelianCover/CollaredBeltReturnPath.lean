import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Normed.Field.Basic

/-! A path returning through the exterior is extended by
linear handle arcs so that the return has prescribed end germs. -/

namespace Uniruledness.AbelianCover

open Set Topology
open scoped unitInterval

noncomputable section

variable {Y : Type*} [TopologicalSpace Y]

/-- The parameter interval of an axis through the handle. -/
abbrev HandleAxis (r : ℝ) := Icc (-r) r

private def axisZero {r : ℝ} (hr : 0 ≤ r) : HandleAxis r := ⟨0, by constructor <;> linarith⟩
private def axisRight {r : ℝ} (hr : 0 ≤ r) : HandleAxis r := ⟨r, by constructor <;> linarith⟩
private def axisLeft {r : ℝ} (hr : 0 ≤ r) : HandleAxis r := ⟨-r, by constructor <;> linarith⟩

set_option maxHeartbeats 8000000 in
/-- Add handle arcs before and after the exterior path.
The trimmed return path stays off the belt and agrees
with the axis near both of its trimmed endpoints. -/
theorem exists_collared_belt_return_path
    {r : ℝ} (hr : 0 < r) (axis : C(HandleAxis r, Y))
    (B : Set Y) (hAxis : ∀ v : HandleAxis r, axis v ∈ B ↔ v.val = 0)
    (back : Path (axis (axisRight hr.le)) (axis (axisLeft hr.le)))
    (hBack : ∀ t : I, back t ∉ B) :
    ∃ f : C(ℝ, Y),
      (∀ t ∈ Ioo 0 (1 / 2), ∃ x : HandleAxis r, x.val = 2 * r * t ∧ f t = axis x) ∧
      (∀ t ∈ Ioo (3 / 4) 1, ∃ x : HandleAxis r, x.val = 4 * r * (t - 1) ∧ f t = axis x) ∧
      MapsTo f (Icc (1 / 4) (7 / 8)) Bᶜ := by
  let plus (t : I) : HandleAxis r := ⟨r * t.val,
    ⟨by nlinarith [mul_nonneg hr.le t.property.1],
      (mul_le_mul_of_nonneg_left t.property.2 hr.le).trans_eq (mul_one r)⟩⟩
  let minus (t : I) : HandleAxis r := ⟨r * (t.val - 1),
    ⟨by nlinarith [mul_nonneg hr.le t.property.1],
      (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr t.property.2)).trans hr.le⟩⟩
  have hPlus : Continuous plus := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hMinus : Continuous minus :=
    (continuous_const.mul (continuous_subtype_val.sub continuous_const)).subtype_mk _
  let p : Path (axis (axisZero hr.le)) (axis (axisRight hr.le)) :=
    ⟨⟨fun t => axis (plus t), axis.continuous.comp hPlus⟩,
      congrArg axis (Subtype.ext (mul_zero r)), congrArg axis (Subtype.ext (mul_one r))⟩
  let q : Path (axis (axisLeft hr.le)) (axis (axisZero hr.le)) :=
    ⟨⟨fun t => axis (minus t), axis.continuous.comp hMinus⟩,
      congrArg axis (Subtype.ext (by change r * (0 - 1) = -r; ring)),
      congrArg axis (Subtype.ext (by change r * (1 - 1) = 0; ring))⟩
  let γ := p.trans (back.trans q)
  let f : C(ℝ, Y) := ⟨γ.extend, γ.continuous_extend⟩
  have hLeft (t : I) (ht : t.val ≤ 1 / 2) :
      ∃ v : HandleAxis r, v.val = 2 * r * t.val ∧ γ t = axis v := by
    let x : I := ⟨2 * t.val, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩
    refine ⟨plus x, by change r * (2 * t.val) = 2 * r * t.val; ring, ?_⟩
    rw [Path.trans_apply, dite_eq_left ht]
    rfl
  have hRight (t : I) (ht : 3 / 4 < t.val) :
      ∃ v : HandleAxis r, v.val = 4 * r * (t.val - 1) ∧ γ t = axis v := by
    have ht' : ¬ t.val ≤ 1 / 2 := by linarith
    let x : I := ⟨2 * t.val - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.mp ht').le, t.property.2⟩⟩
    have hx : ¬ x.val ≤ 1 / 2 := by change ¬ 2 * t.val - 1 ≤ 1 / 2; linarith
    let y : I := ⟨2 * x.val - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.mp hx).le, x.property.2⟩⟩
    refine ⟨minus y, by change r * ((2 * (2 * t.val - 1) - 1) - 1) = _; ring, ?_⟩
    rw [Path.trans_apply, dite_eq_right ht']
    change (back.trans q) x = axis (minus y)
    rw [Path.trans_apply, dite_eq_right hx]
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t ht
    let u : I := ⟨t, ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩⟩
    obtain ⟨v, hv, he⟩ := hLeft u ht.2.le
    exact ⟨v, hv, (γ.extend_extends' u).trans he⟩
  · intro t ht
    let u : I := ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 3 / 4).trans ht.1.le, ht.2.le⟩⟩
    obtain ⟨v, hv, he⟩ := hRight u ht.1
    exact ⟨v, hv, (γ.extend_extends' u).trans he⟩
  · intro t ht
    let u : I := ⟨t, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans ht.1,
      ht.2.trans (by norm_num)⟩⟩
    change γ.extend t ∉ B
    rw [show γ.extend t = γ u from γ.extend_extends' u]
    by_cases h₁ : t ≤ 1 / 2
    · obtain ⟨v, hv, hVal⟩ := hLeft u h₁
      rw [hVal, hAxis, hv]
      exact ne_of_gt (mul_pos (mul_pos (by norm_num) hr) ((by norm_num : (0 : ℝ) < 1 / 4).trans_le ht.1))
    · by_cases h₂ : t ≤ 3 / 4
      · rw [Path.trans_apply, dite_eq_right h₁, Path.trans_apply]
        split_ifs with hx
        · exact hBack _
        · exact False.elim (hx (by change 2 * t - 1 ≤ 1 / 2; linarith))
      · obtain ⟨v, hv, hVal⟩ := hRight u (lt_of_not_ge h₂)
        rw [hVal, hAxis, hv]
        exact ne_of_lt (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hr)
          (sub_neg.mpr (ht.2.trans_lt (by norm_num))))

end

end Uniruledness.AbelianCover

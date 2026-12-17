import Uniruledness.AbelianCover.FramedTubeExteriorPaths

/-! An arc through a handle can be closed into a loop
through the exterior, meeting the belt sphere once. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology
open scoped unitInterval

noncomputable section

universe u

variable {E V X Y : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]

private abbrev S (W : Type u) [NormedAddCommGroup W] := sphere (0 : W) 1

private def antipodal (p : S E) : S E :=
  ⟨-p.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_neg]
    exact mem_sphere_zero_iff_norm.mp p.property)⟩

set_option maxHeartbeats 8400000 in
/-- A path through the handle along a diameter and a path
back through the exterior yield a belt-crossing loop. Its
diameter is parametrized linearly near the single crossing. -/
theorem exists_handle_belt_crossing_loop
    (T : OpenPartialHomeomorph (S E × V) X) (H : OpenPartialHomeomorph (E × S V) Y)
    {a e R₁ R₂ : ℝ} (ha : 0 < a) (hae : a < e) (he₁ : e < R₁) (he₂ : e < R₂)
    (hT : T.source = univ ×ˢ ball (0 : V) R₁)
    (hH : H.source = ball (0 : E) R₂ ×ˢ univ)
    (ρLow : X → ℝ) (hρLow : Continuous ρLow)
    (hTρ : ∀ p v, ‖v‖ < R₁ → ρLow (T (p, v)) = ‖v‖)
    (hTT : T.target = {x | ρLow x < R₁})
    (ρHigh : Y → ℝ) (hBelt : ∀ q : S V, ρHigh (H (0, q)) ≤ a)
    (D : C({x : X // a < ρLow x}, {y : Y // a < ρHigh y}))
    (p : S E) (q : S V)
    (hMatch : ∀ z : {x : X // a < ρLow x}, ∀ v : S E,
      z.val = T (v, e • q.val) → (D z).val = H (e • v.val, q))
    (hDim : 1 < finrank ℝ V) :
    ∃ γ : Path (H (-e • p.val, q)) (H (-e • p.val, q)),
      (∀ t : I, t.val ≤ 1 / 2 → γ t = H ((e * (4 * t.val - 1)) • p.val, q)) ∧
      ∀ t : I, γ t ∈ range (fun z : S V => H (0, z)) ↔ t.val = 1 / 4 := by
  have he : 0 < e := ha.trans hae
  have hb (v : V) (h : ‖v‖ < R₁) : ∀ w : S E, (w, v) ∈ T.source := by
    rw [hT]
    exact fun _ => ⟨mem_univ _, mem_ball_zero_iff.mpr h⟩
  let b := (e + R₁) / 2
  have heb : e < b := by dsimp [b]; linarith
  have hbR : b < R₁ := by dsimp [b]; linarith
  have hBelow : ρLow ⁻¹' Iio b = T '' (univ ×ˢ ball (0 : V) b) := by
    ext x
    constructor
    · intro hx
      have hx₁ : x ∈ T.target := hTT.symm ▸ (hx.trans hbR)
      let z := T.symm x
      have hz := T.map_target hx₁
      have hzNorm : ‖z.2‖ < R₁ := by rw [hT] at hz; exact mem_ball_zero_iff.mp hz.2
      have hEq := hTρ z.1 z.2 hzNorm
      change ρLow (T z) = ‖z.2‖ at hEq
      rw [T.right_inv hx₁] at hEq
      exact ⟨z, ⟨mem_univ _, mem_ball_zero_iff.mpr (hEq.symm.trans_lt hx)⟩, T.right_inv hx₁⟩
    · rintro ⟨z, hz, rfl⟩
      have hzB := mem_ball_zero_iff.mp hz.2
      change ρLow (T z) < b
      rw [hTρ z.1 z.2 (hzB.trans hbR)]
      exact hzB
  have hq : ‖e • q.val‖ = e := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, mem_sphere_zero_iff_norm.mp q.property, mul_one]
  let x (v : S E) : {x : X // a < ρLow x} :=
    ⟨T (v, e • q.val), by rw [hTρ _ _ (hq.trans_lt he₁), hq]; exact hae⟩
  have hBack : Joined (x p) (x (antipodal p)) :=
    framedTube_radialExterior_joined T ha hae heb hbR hT ρLow hρLow
      (fun v w hw => hTρ v w (hw.trans_lt hbR)) hBelow hDim _ _ (PathConnectedSpace.joined _ _)
  have hL : (D (x (antipodal p))).val = H (-e • p.val, q) := by
    rw [hMatch _ _ rfl]
    change H (e • (-p.val), q) = H (-e • p.val, q)
    rw [smul_neg, neg_smul]
  have hR : (D (x p)).val = H (e • p.val, q) := hMatch _ _ rfl
  let back := (hBack.some.map (continuous_subtype_val.comp D.continuous)).cast hR.symm hL.symm
  let v (t : I) : E := (e * (2 * t.val - 1)) • p.val
  have hV (t : I) : ‖v t‖ ≤ e := by
    change ‖(e * (2 * t.val - 1)) • p.val‖ ≤ e
    rw [norm_smul, mem_sphere_zero_iff_norm.mp p.property, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos he]
    have hBound : |2 * t.val - 1| ≤ 1 := abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    exact (mul_le_mul_of_nonneg_left hBound he.le).trans_eq (mul_one e)
  have hSrc (t : I) : (v t, q) ∈ H.source := by
    rw [hH]
    exact ⟨mem_ball_zero_iff.mpr ((hV t).trans_lt he₂), mem_univ _⟩
  let forth : Path (H (-e • p.val, q)) (H (e • p.val, q)) :=
    ⟨⟨fun t => H (v t, q), H.continuousOn.comp_continuous
      ((continuous_const.mul (((continuous_const.mul continuous_subtype_val)).sub continuous_const)).smul
        continuous_const |>.prodMk continuous_const) hSrc⟩,
      by change H ((e * (2 * 0 - 1)) • p.val, q) = _; congr 3 <;> ring,
      by change H ((e * (2 * 1 - 1)) • p.val, q) = _; congr 3 <;> ring⟩
  have hForth (t : I) : forth t ∈ range (fun z : S V => H (0, z)) ↔ t.val = 1 / 2 := by
    constructor
    · rintro ⟨z, hz⟩
      have hZero : ((0 : E), z) ∈ H.source := by rw [hH]; exact ⟨mem_ball_zero_iff.mpr (by simpa using he.trans he₂), mem_univ _⟩
      have hv : v t = 0 := (congrArg Prod.fst (H.injOn hZero (hSrc t) hz)).symm
      have hp : p.val ≠ 0 := by
        intro h
        have heq := mem_sphere_zero_iff_norm.mp p.property
        rw [h, norm_zero] at heq
        exact zero_ne_one heq
      have hEq : e * (2 * t.val - 1) = 0 := (smul_eq_zero.mp hv).resolve_right hp
      have heq := (mul_eq_zero.mp hEq).resolve_left he.ne'
      linarith
    · intro h
      refine ⟨q, ?_⟩
      change H (0, q) = H (v t, q)
      rw [show v t = 0 by dsimp [v]; rw [h]; simp]
  have hBackOff (t : I) : back t ∉ range (fun z : S V => H (0, z)) := by
    rintro ⟨z, hz⟩
    have hOff : a < ρHigh (back t) := (D (hBack.some t)).property
    apply (hBelt z).not_gt
    change H (0, z) = back t at hz
    rwa [hz]
  refine ⟨forth.trans back, ?_, fun t => ?_⟩
  · intro t ht
    rw [Path.trans_apply, dite_eq_left ht]
    change H ((e * (2 * (2 * t.val) - 1)) • p.val, q) = _
    rw [show 2 * (2 * t.val) = 4 * t.val by ring]
  · rw [Path.trans_apply]
    split_ifs with ht
    · rw [hForth]
      change 2 * t.val = 1 / 2 ↔ t.val = 1 / 4
      constructor <;> intro hh <;> linarith
    · exact iff_of_false (hBackOff _) (fun heq => ht (by linarith))

end

end Uniruledness.AbelianCover

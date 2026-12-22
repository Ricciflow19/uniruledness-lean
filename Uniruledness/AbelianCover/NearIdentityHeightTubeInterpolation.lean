import Uniruledness.AbelianCover.AdjacentHeightTubeInterpolation

/-! A normal derivative equal to the identity at one
height provides a whole interval on which the coordinate
transition can be interpolated. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The segment from the identity to a linear map at
operator-norm distance below one is injective throughout. -/
theorem injective_linear_interpolation_of_norm_sub_id_lt_one
    (L : V →L[ℝ] V) (hL : ‖L - ContinuousLinearMap.id ℝ V‖ < 1)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    Injective (fun v : V => (1 - a) • v + a • L v) := by
  let A := ContinuousLinearMap.id ℝ V
  let K := (1 - a) • A + a • L
  change Injective K
  apply (injective_iff_map_eq_zero K).mpr
  intro v hv
  by_contra hv₀
  have hM : v + a • (L - A) v = 0 := by
    have he : K v = (1 - a) • v + a • L v := rfl
    rw [he] at hv
    rw [sub_smul, one_smul] at hv
    rw [sub_apply, ContinuousLinearMap.id_apply, smul_sub]
    simpa only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hv
  have hEq : v = -(a • (L - A) v) := eq_neg_of_add_eq_zero_left hM
  have hNorm : ‖v‖ = a * ‖(L - A) v‖ := by
    have h := congrArg norm hEq
    rwa [norm_neg, norm_smul, Real.norm_of_nonneg ha.1] at h
  have hSmall : ‖(L - A) v‖ < ‖v‖ := calc
    ‖(L - A) v‖ ≤ ‖L - A‖ * ‖v‖ := (L - A).le_opNorm v
    _ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hL (norm_pos_iff.mpr hv₀)
    _ = ‖v‖ := one_mul _
  have hLe := mul_le_of_le_one_left (norm_nonneg ((L - A) v)) ha.2
  exact hSmall.not_ge (hNorm.trans_le hLe).ge

variable {E M : Type*} [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 4200000 in
/-- Two height-preserving tube charts with a common central
curve can be joined locally through any smooth switch with
values in the unit interval if their normal derivative
agrees at the reference height. -/
theorem exists_near_identity_height_tube_interpolation
    (f : M → ℝ) (T₀ T₁ : OpenPartialHomeomorph (ℝ × V) M)
    (hT₀ : ContMDiffOn (J (V := V)) (Model E) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model E) (J (V := V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (J (V := V)) (Model E) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model E) (J (V := V)) ∞ T₁.symm T₁.target)
    (hHeight₀ : ∀ z ∈ T₀.source, f (T₀ z) = z.1)
    (hHeight₁ : ∀ z ∈ T₁.source, f (T₁ z) = z.1)
    (t₀ : ℝ)
    (hCenter : ∀ᶠ t in 𝓝 t₀, (t, 0) ∈ T₀.source ∧ (t, 0) ∈ T₁.source ∧ T₀ (t, 0) = T₁ (t, 0))
    (hD : ContinuousAt (fun t : ℝ => fderiv ℝ (fun w : V => (T₁.symm (T₀ (t, w))).2) 0) t₀)
    (hD₀ : fderiv ℝ (fun w : V => (T₁.symm (T₀ (t₀, w))).2) 0 = ContinuousLinearMap.id ℝ V) :
    ∃ δ > 0, ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → (∀ t, α t ∈ Icc 0 1) →
      ∃ (r : ℝ) (U : Set ℝ) (S : OpenPartialHomeomorph (ℝ × V) M),
        0 < r ∧ IsOpen U ∧ Icc (t₀ - δ) (t₀ + δ) ⊆ U ∧ S.source = U ×ˢ ball 0 r ∧
        ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
        ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
        (∀ z ∈ S.source, f (S z) = z.1) ∧
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ), S (t, 0) = T₀ (t, 0)) ∧
        ∀ z ∈ S.source, (α z.1 = 0 → S z = T₁ z) ∧ (α z.1 = 1 → S z = T₀ z) := by
  let L (t : ℝ) := fderiv ℝ (fun w : V => (T₁.symm (T₀ (t, w))).2) 0
  let A := ContinuousLinearMap.id ℝ V
  have hBall : ∀ᶠ t in 𝓝 t₀, L t ∈ ball A 1 := by
    apply hD
    change ball A 1 ∈ 𝓝 (L t₀)
    rw [show L t₀ = A from hD₀]
    exact isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  obtain ⟨ρ, hρ, hρData⟩ := Metric.mem_nhds_iff.mp (hCenter.and hBall)
  let δ := ρ / 2
  have hδ : 0 < δ := half_pos hρ
  have hK (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) : t ∈ ball t₀ ρ := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have hLt : δ < ρ := half_lt_self hρ
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨δ, hδ, fun α hα hRange => ?_⟩
  refine exists_adjacent_height_tube_interpolation f T₀ T₁ hT₀ hTi₀ hT₁ hTi₁
    hHeight₀ hHeight₁ isCompact_Icc ?_ α hα ?_
  · intro t ht
    exact (isOpen_ball.eventually_mem (hK t ht)).mono fun s hs => (hρData hs).1
  · intro t ht
    apply injective_linear_interpolation_of_norm_sub_id_lt_one (L t) ?_ (hRange t)
    have he : L t ∈ ball A 1 := (hρData (hK t ht)).2
    rwa [mem_ball, dist_eq_norm] at he

end

end Uniruledness.AbelianCover

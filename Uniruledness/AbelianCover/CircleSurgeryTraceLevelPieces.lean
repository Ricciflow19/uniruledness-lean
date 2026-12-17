import Uniruledness.AbelianCover.CircleSurgeryTraceOpenGluing

/-! The trace's exterior, upper cap and lower framed disk have
their standard topology on the distinguished height levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev HandleModel (n : ℕ) := ℂ × Euc (n + 1)

variable {M : Type} [TopologicalSpace M]

/-- Each level in the exterior product collar is the same
retained piece, with its original topology. -/
def circleSurgeryTraceOutsideLevel (l u t : ℝ) (ht : t ∈ Ioo l u) :
    M ≃ₜ {x : circleSurgeryTraceOutside M l u // x.val.1 = t} := by
  let X := circleSurgeryTraceOutside M l u
  refine
    { toFun := fun x => ⟨⟨(t, x), ht, mem_univ _⟩, rfl⟩
      invFun := fun y => y.val.val.2
      left_inv := fun _ => rfl
      right_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext y.property.symm rfl))
      continuous_toFun := ?_
      continuous_invFun := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) }
  exact ((continuous_const.prodMk continuous_id).subtype_mk _).subtype_mk _

private theorem circleSurgeryTrace_negLevel_radius_iff {n : ℕ} {τ b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (z : Circle × Euc (n + 1)) :
    quadraticMorseSquaredRadius (negativeQuadraticMorseLevel τ hτ z).val < τ + 2 * b ^ 2 ↔
      ‖z.2‖ < b := by
  have h : quadraticMorseSquaredRadius (negativeQuadraticMorseLevel τ hτ z).val = τ + 2 * ‖z.2‖ ^ 2 :=
    negativeQuadraticMorseLevel_radius (E := ℂ) τ hτ z
  rw [h]
  exact ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) hb.le).mp (by linarith),
    fun h => by linarith [(sq_lt_sq₀ (norm_nonneg _) hb.le).mpr h]⟩

private theorem circleSurgeryTrace_posLevel_radius_iff {n : ℕ} {τ b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (z : ℂ × sphere (0 : Euc (n + 1)) 1) :
    quadraticMorseSquaredRadius (positiveQuadraticMorseLevel τ hτ z).val < τ + 2 * b ^ 2 ↔
      ‖z.1‖ < b := by
  have h : quadraticMorseSquaredRadius (positiveQuadraticMorseLevel τ hτ z).val = τ + 2 * ‖z.1‖ ^ 2 :=
    positiveQuadraticMorseLevel_radius τ hτ z
  rw [h]
  exact ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) hb.le).mp (by linarith),
    fun h => by linarith [(sq_lt_sq₀ (norm_nonneg _) hb.le).mpr h]⟩

/-- The model lower level cut at its outer radius is the
original product of the attaching circle and normal disk. -/
abbrev circleSurgeryTraceLowerDisk (n : ℕ) (b : ℝ) : Opens (Circle × Euc (n + 1)) :=
  ⟨univ ×ˢ ball (0 : Euc (n + 1)) b, isOpen_univ.prod isOpen_ball⟩

set_option maxHeartbeats 5700000 in
/-- The lower disk fills the handle portion of the trace level at
the distinguished negative height. -/
def circleSurgeryTraceLowerHandleLevel {n : ℕ} {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b)
    (ht : -τ ∈ Ioo l u) :
    circleSurgeryTraceLowerDisk n b ≃ₜ
      {y : circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2) // quadraticMorseFunction y.val = -τ} := by
  let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
  let D := negativeQuadraticMorseLevel (E := ℂ) (V := Euc (n + 1)) τ hτ
  let S := {y : Y // quadraticMorseFunction y.val = -τ}
  let v (x : S) : {z : HandleModel n // quadraticMorseFunction z = -τ} := ⟨x.val.val, x.property⟩
  let j (z : circleSurgeryTraceLowerDisk n b) : S := by
    have hr := (circleSurgeryTrace_negLevel_radius_iff hτ hb z.val).mpr (mem_ball_zero_iff.mp z.property.2)
    exact ⟨⟨(D z.val).val, (D z.val).property.symm ▸ ht, hr⟩, (D z.val).property⟩
  let k (x : S) : circleSurgeryTraceLowerDisk n b := by
    have he := D.apply_symm_apply (v x)
    have hh : quadraticMorseSquaredRadius (D (D.symm (v x))).val < τ + 2 * b ^ 2 := by
      rw [he]
      exact x.val.property.2
    exact ⟨D.symm (v x), mem_univ _, mem_ball_zero_iff.mpr
      ((circleSurgeryTrace_negLevel_radius_iff hτ hb _).mp hh)⟩
  refine
    { toFun := j
      invFun := k
      left_inv := fun x => Subtype.ext (D.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (Subtype.ext (show (D (D.symm (v x))).val = (v x).val from
        congrArg (fun z => z.val) (D.apply_symm_apply (v x))))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact ((continuous_subtype_val.comp (D.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  · exact (D.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

set_option maxHeartbeats 5700000 in
/-- The upper cap fills the handle portion of the trace level at
the distinguished positive height. -/
def circleSurgeryTraceUpperHandleLevel {n : ℕ} {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b)
    (ht : τ ∈ Ioo l u) :
    circleSurgeryCap n b ≃ₜ
      {y : circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2) // quadraticMorseFunction y.val = τ} := by
  let Y := circleSurgeryTraceHandle n l u (τ + 2 * b ^ 2)
  let D := positiveQuadraticMorseLevel (E := ℂ) (V := Euc (n + 1)) τ hτ
  let S := {y : Y // quadraticMorseFunction y.val = τ}
  let v (x : S) : {z : HandleModel n // quadraticMorseFunction z = τ} := ⟨x.val.val, x.property⟩
  let j (z : circleSurgeryCap n b) : S := by
    have hr := (circleSurgeryTrace_posLevel_radius_iff hτ hb z.val).mpr z.property
    exact ⟨⟨(D z.val).val, (D z.val).property.symm ▸ ht, hr⟩, (D z.val).property⟩
  let k (x : S) : circleSurgeryCap n b := by
    have hh : quadraticMorseSquaredRadius (D (D.symm (v x))).val < τ + 2 * b ^ 2 := by
      rw [D.apply_symm_apply]
      exact x.val.property.2
    exact ⟨D.symm (v x), (circleSurgeryTrace_posLevel_radius_iff hτ hb _).mp hh⟩
  refine
    { toFun := j
      invFun := k
      left_inv := fun x => Subtype.ext (D.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (Subtype.ext (show (D (D.symm (v x))).val = (v x).val from
        congrArg (fun z => z.val) (D.apply_symm_apply (v x))))
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact ((continuous_subtype_val.comp (D.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  · exact (D.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

end

end Uniruledness.AbelianCover

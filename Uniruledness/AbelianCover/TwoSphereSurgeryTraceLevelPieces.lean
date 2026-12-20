import Uniruledness.AbelianCover.TwoSphereSurgeryTraceOpenGluing
import Uniruledness.AbelianCover.CircleSurgeryTraceLevelPieces

/-! The trace's exterior, upper cap and lower framed disk have
their standard topology on the distinguished height levels. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev HandleModel := Euc 3 × Euc 4

variable {M : Type} [TopologicalSpace M]

private theorem twoSphereSurgeryTrace_negLevel_radius_iff {τ b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (z : sphere (0 : Euc 3) 1 × Euc 4) :
    quadraticMorseSquaredRadius (negativeQuadraticMorseLevel τ hτ z).val < τ + 2 * b ^ 2 ↔
      ‖z.2‖ < b := by
  have h : quadraticMorseSquaredRadius (negativeQuadraticMorseLevel τ hτ z).val = τ + 2 * ‖z.2‖ ^ 2 :=
    negativeQuadraticMorseLevel_radius (E := Euc 3) τ hτ z
  rw [h]
  exact ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) hb.le).mp (by linarith),
    fun h => by linarith [(sq_lt_sq₀ (norm_nonneg _) hb.le).mpr h]⟩

private theorem twoSphereSurgeryTrace_posLevel_radius_iff {τ b : ℝ}
    (hτ : 0 < τ) (hb : 0 < b) (z : Euc 3 × sphere (0 : Euc 4) 1) :
    quadraticMorseSquaredRadius (positiveQuadraticMorseLevel τ hτ z).val < τ + 2 * b ^ 2 ↔
      ‖z.1‖ < b := by
  have h : quadraticMorseSquaredRadius (positiveQuadraticMorseLevel τ hτ z).val = τ + 2 * ‖z.1‖ ^ 2 :=
    positiveQuadraticMorseLevel_radius τ hτ z
  rw [h]
  exact ⟨fun h => (sq_lt_sq₀ (norm_nonneg _) hb.le).mp (by linarith),
    fun h => by linarith [(sq_lt_sq₀ (norm_nonneg _) hb.le).mpr h]⟩

/-- The model lower level cut at its outer radius is the
original product of the attaching sphere and normal disk. -/
abbrev twoSphereSurgeryTraceLowerDisk (b : ℝ) : Opens (sphere (0 : Euc 3) 1 × Euc 4) :=
  ⟨univ ×ˢ ball (0 : Euc 4) b, isOpen_univ.prod isOpen_ball⟩

set_option maxHeartbeats 5700000 in
/-- The lower disk fills the handle portion of the trace level at
the distinguished negative height. -/
def twoSphereSurgeryTraceLowerHandleLevel {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b)
    (ht : -τ ∈ Ioo l u) :
    twoSphereSurgeryTraceLowerDisk b ≃ₜ
      {y : twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2) // quadraticMorseFunction y.val = -τ} := by
  let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
  let D := negativeQuadraticMorseLevel (E := Euc 3) (V := Euc 4) τ hτ
  let S := {y : Y // quadraticMorseFunction y.val = -τ}
  let v (x : S) : {z : HandleModel // quadraticMorseFunction z = -τ} := ⟨x.val.val, x.property⟩
  let j (z : twoSphereSurgeryTraceLowerDisk b) : S := by
    have hr := (twoSphereSurgeryTrace_negLevel_radius_iff hτ hb z.val).mpr (mem_ball_zero_iff.mp z.property.2)
    exact ⟨⟨(D z.val).val, (D z.val).property.symm ▸ ht, hr⟩, (D z.val).property⟩
  let k (x : S) : twoSphereSurgeryTraceLowerDisk b := by
    have he := D.apply_symm_apply (v x)
    have hh : quadraticMorseSquaredRadius (D (D.symm (v x))).val < τ + 2 * b ^ 2 := by
      rw [he]
      exact x.val.property.2
    exact ⟨D.symm (v x), mem_univ _, mem_ball_zero_iff.mpr
      ((twoSphereSurgeryTrace_negLevel_radius_iff hτ hb _).mp hh)⟩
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
def twoSphereSurgeryTraceUpperHandleLevel {τ l u b : ℝ} (hτ : 0 < τ) (hb : 0 < b)
    (ht : τ ∈ Ioo l u) :
    twoSphereSurgeryCap b ≃ₜ
      {y : twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2) // quadraticMorseFunction y.val = τ} := by
  let Y := twoSphereSurgeryTraceHandle l u (τ + 2 * b ^ 2)
  let D := positiveQuadraticMorseLevel (E := Euc 3) (V := Euc 4) τ hτ
  let S := {y : Y // quadraticMorseFunction y.val = τ}
  let v (x : S) : {z : HandleModel // quadraticMorseFunction z = τ} := ⟨x.val.val, x.property⟩
  let j (z : twoSphereSurgeryCap b) : S := by
    have hr := (twoSphereSurgeryTrace_posLevel_radius_iff hτ hb z.val).mpr z.property
    exact ⟨⟨(D z.val).val, (D z.val).property.symm ▸ ht, hr⟩, (D z.val).property⟩
  let k (x : S) : twoSphereSurgeryCap b := by
    have hh : quadraticMorseSquaredRadius (D (D.symm (v x))).val < τ + 2 * b ^ 2 := by
      rw [D.apply_symm_apply]
      exact x.val.property.2
    exact ⟨D.symm (v x), (twoSphereSurgeryTrace_posLevel_radius_iff hτ hb _).mp hh⟩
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

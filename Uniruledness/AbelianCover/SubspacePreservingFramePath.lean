import Uniruledness.AbelianCover.SmoothTransverseFramePath
import Uniruledness.AbelianCover.QuadraticMorseOrientationCorrection

/-! Orient the two blocks of a triangular transverse frame independently.
Its path to the identity then preserves the chosen coordinate plane. -/

namespace Uniruledness.AbelianCover

open Function Module
open scoped ContDiff

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The second coordinate plane in the transverse model. -/
def verticalMorseSubmodule (E V : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] :
    Submodule ℝ (E × V) := (LinearMap.fst ℝ E V).ker

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
@[simp] theorem mem_verticalMorseSubmodule (z : E × V) :
    z ∈ verticalMorseSubmodule E V ↔ z.1 = 0 := Iff.rfl

private theorem exists_orientation_correcting_isometry [Nontrivial E] (A : E ≃L[ℝ] E) :
    ∃ R : E ≃ₗᵢ[ℝ] E, 0 < (R.toContinuousLinearEquiv.trans A).toLinearMap.det := by
  by_cases h : 0 < A.toLinearMap.det
  · refine ⟨LinearIsometryEquiv.refl ℝ E, ?_⟩
    change 0 < (A.toLinearMap.comp LinearMap.id).det
    rwa [LinearMap.comp_id]
  · obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_det_neg_one (V := E)
    refine ⟨R, ?_⟩
    change 0 < (A.toLinearMap.comp R.toLinearMap).det
    rw [LinearMap.det_comp, hR, mul_neg, mul_one]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) A.toLinearEquiv.isUnit_det'.ne_zero)

set_option maxHeartbeats 12000000 in
/-- A linear isomorphism preserving the second coordinate plane
is joined to the identity after independent isometric corrections
of the two coordinate orientations. The entire path preserves the plane. -/
theorem exists_subspace_preserving_corrected_frame_path [Nontrivial E] [Nontrivial V]
    (A : (E × V) ≃L[ℝ] (E × V)) (hPlane : ∀ z : E × V, (A z).1 = 0 ↔ z.1 = 0) :
    ∃ (R₀ : E ≃ₗᵢ[ℝ] E) (R₁ : V ≃ₗᵢ[ℝ] V) (T : ℝ → (E × V) ≃L[ℝ] (E × V)),
      Continuous (fun t => (T t).toContinuousLinearMap) ∧
      (T 0).toContinuousLinearMap = ContinuousLinearMap.id ℝ (E × V) ∧
      (T 1).toContinuousLinearMap =
        ((R₀.toContinuousLinearEquiv.prodCongr R₁.toContinuousLinearEquiv).trans A).toContinuousLinearMap ∧
      ∀ t z, (T t z).1 = 0 ↔ z.1 = 0 := by
  let π₀ := ContinuousLinearMap.fst ℝ E V
  let π₁ := ContinuousLinearMap.snd ℝ E V
  let ι₀ := ContinuousLinearMap.inl ℝ E V
  let ι₁ := ContinuousLinearMap.inr ℝ E V
  let B := π₀.comp (A.toContinuousLinearMap.comp ι₀)
  let D := π₁.comp (A.toContinuousLinearMap.comp ι₁)
  let C := π₁.comp (A.toContinuousLinearMap.comp ι₀)
  have hB (e : E) : B e = (A (e, 0)).1 := rfl
  have hD (v : V) : D v = (A (0, v)).2 := rfl
  have hC (e : E) : C e = (A (e, 0)).2 := rfl
  have hA₁ (v : V) : (A (0, v)).1 = 0 := (hPlane (0, v)).mpr rfl
  have hAeq (e : E) (v : V) : A (e, v) = (B e, C e + D v) := by
    rw [show (e, v) = (e, (0 : V)) + ((0 : E), v) from by simp, map_add, hB, hC, hD]
    exact Prod.ext (by change (A (e, 0)).1 + (A (0, v)).1 = _; rw [hA₁, add_zero]) rfl
  have hBI : Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    exact fun e he => (hPlane (e, 0)).mp ((hB e).symm.trans he)
  have hDI : Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have he : A (0, v) = 0 := Prod.ext (hA₁ v) ((hD v).symm.trans hv)
    exact congrArg Prod.snd (A.injective (he.trans (map_zero A).symm))
  let B₀ := (LinearEquiv.ofBijective B.toLinearMap ⟨hBI, LinearMap.injective_iff_surjective.mp hBI⟩).toContinuousLinearEquiv
  let D₀ := (LinearEquiv.ofBijective D.toLinearMap ⟨hDI, LinearMap.injective_iff_surjective.mp hDI⟩).toContinuousLinearEquiv
  obtain ⟨R₀, hR₀⟩ := exists_orientation_correcting_isometry B₀
  obtain ⟨R₁, hR₁⟩ := exists_orientation_correcting_isometry D₀
  let B₁ := (R₀.toContinuousLinearEquiv.trans B₀).toContinuousLinearMap
  let D₁ := (R₁.toContinuousLinearEquiv.trans D₀).toContinuousLinearMap
  let C₁ := C.comp R₀.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨Bt, hBt, hBIv, hBt₀, hBt₁⟩ := exists_smooth_positive_transverse_frame_path_any_dimension B₁ hR₀
  obtain ⟨Dt, hDt, hDIv, hDt₀, hDt₁⟩ := exists_smooth_positive_transverse_frame_path_any_dimension D₁ hR₁
  let σ := Real.smoothTransition
  let T₀ (t : ℝ) := ι₀.comp ((Bt t).comp π₀) + ι₁.comp ((σ t • C₁).comp π₀ + (Dt t).comp π₁)
  have hT₀ : Continuous T₀ :=
    (continuous_const.clm_comp (hBt.continuous.clm_comp continuous_const)).add
      (continuous_const.clm_comp (((Real.smoothTransition.continuous.smul continuous_const).clm_comp
        continuous_const).add (hDt.continuous.clm_comp continuous_const)))
  have hEval (t : ℝ) (z : E × V) : T₀ t z = (Bt t z.1, σ t • C₁ z.1 + Dt t z.2) := by
    change (Bt t z.1, (0 : V)) + (0, σ t • C₁ z.1 + Dt t z.2) = _
    simp
  have hInj (t : ℝ) : Injective (T₀ t) := by
    obtain ⟨B', hB'⟩ := hBIv t
    obtain ⟨D', hD'⟩ := hDIv t
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    rw [hEval, hEval, ← hB', ← hD'] at h
    have h₁ : x = x' := B'.injective (congrArg Prod.fst h)
    subst x'
    exact Prod.ext rfl (D'.injective (add_left_cancel (congrArg Prod.snd h)))
  let T (t : ℝ) := (LinearEquiv.ofBijective (T₀ t).toLinearMap
    ⟨hInj t, LinearMap.injective_iff_surjective.mp (hInj t)⟩).toContinuousLinearEquiv
  refine ⟨R₀, R₁, T, hT₀, ?_, ?_, ?_⟩
  · change T₀ 0 = ContinuousLinearMap.id ℝ (E × V)
    apply ContinuousLinearMap.ext
    intro z
    rw [hEval, hBt₀ _ le_rfl, hDt₀ _ le_rfl, show σ 0 = 0 from Real.smoothTransition.zero_of_nonpos le_rfl]
    simp
  · change T₀ 1 = ((R₀.toContinuousLinearEquiv.prodCongr R₁.toContinuousLinearEquiv).trans A).toContinuousLinearMap
    apply ContinuousLinearMap.ext
    intro z
    rw [hEval, hBt₁ _ le_rfl, hDt₁ _ le_rfl, show σ 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl, one_smul]
    change (B (R₀ z.1), C (R₀ z.1) + D (R₁ z.2)) = A (R₀ z.1, R₁ z.2)
    exact (hAeq _ _).symm
  · intro t z
    change (T₀ t z).1 = 0 ↔ z.1 = 0
    rw [hEval]
    obtain ⟨B', hB'⟩ := hBIv t
    change Bt t z.1 = 0 ↔ z.1 = 0
    rw [← hB']
    exact map_eq_zero_iff B' B'.injective

end

end Uniruledness.AbelianCover

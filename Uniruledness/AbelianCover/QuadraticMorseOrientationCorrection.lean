import Uniruledness.AbelianCover.QuadraticMorseAxisSplitting

/-! An orientation change of an endpoint frame can
preserve the transverse Morse quadratic form. -/

namespace Uniruledness.AbelianCover

open Module
open scoped InnerProductSpace

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A nonzero Euclidean space has a reflection of determinant negative one. -/
theorem exists_linearIsometryEquiv_det_neg_one [Nontrivial V] :
    ∃ R : V ≃ₗᵢ[ℝ] V, R.toLinearMap.det = -1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let K := (ℝ ∙ v)ᗮ
  have hK : finrank ℝ Kᗮ = 1 := by
    dsimp [K]
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv]
  exact ⟨K.reflection, by rw [Submodule.det_reflection, hK, pow_one]⟩

/-- Reflect in a single transverse positive or negative
direction, preserving both norm squares and reversing
orientation. -/
theorem exists_quadraticMorse_linear_orientation_reversal
    (hDim : Nontrivial E ∨ Nontrivial V) :
    ∃ R : (E × V) ≃L[ℝ] (E × V), R.toLinearMap.det = -1 ∧
      ∀ z, quadraticMorseFunction (R z) = quadraticMorseFunction z := by
  rcases hDim with hE | hV
  · let := hE
    obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_det_neg_one (V := E)
    let L := (R.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ V)).toContinuousLinearEquiv
    refine ⟨L, ?_, ?_⟩
    · change (LinearMap.prodMap R.toLinearMap (LinearMap.id : V →ₗ[ℝ] V)).det = -1
      rw [LinearMap.det_prodMap, hR, LinearMap.det_id, mul_one]
    · intro z
      change ‖z.2‖ ^ 2 - ‖R z.1‖ ^ 2 = ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2
      rw [R.norm_map]
  · let := hV
    obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_det_neg_one (V := V)
    let L := ((LinearEquiv.refl ℝ E).prodCongr R.toLinearEquiv).toContinuousLinearEquiv
    refine ⟨L, ?_, ?_⟩
    · change (LinearMap.prodMap (LinearMap.id : E →ₗ[ℝ] E) R.toLinearMap).det = -1
      rw [LinearMap.det_prodMap, hR, LinearMap.det_id, one_mul]
    · intro z
      change ‖R z.2‖ ^ 2 - ‖z.1‖ ^ 2 = ‖z.2‖ ^ 2 - ‖z.1‖ ^ 2
      rw [R.norm_map]

/-- Choose the orientation of one endpoint's transverse
coordinates so the two frames can be joined through a
positive-determinant transition. -/
theorem exists_quadraticMorse_frame_orientation_correction
    (hDim : Nontrivial E ∨ Nontrivial V)
    (A B : (E × V) ≃L[ℝ] (E × V)) :
    ∃ R : (E × V) ≃L[ℝ] (E × V),
      (∀ z, quadraticMorseFunction (R z) = quadraticMorseFunction z) ∧
      0 < (A.symm.trans (R.trans B)).toLinearMap.det := by
  let C := A.symm.trans B
  by_cases hPos : 0 < C.toLinearMap.det
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, fun _ => rfl, hPos⟩
  · obtain ⟨R, hR, hQ⟩ := exists_quadraticMorse_linear_orientation_reversal hDim
    have hNeg : C.toLinearMap.det < 0 :=
      lt_of_le_of_ne (not_lt.mp hPos) C.toLinearEquiv.isUnit_det'.ne_zero
    have hEq : (A.symm.trans (R.trans B)).toLinearMap.det =
        C.toLinearMap.det * R.toLinearMap.det := by
      change (B.toLinearMap.comp (R.toLinearMap.comp A.symm.toLinearMap)).det =
        (B.toLinearMap.comp A.symm.toLinearMap).det * R.toLinearMap.det
      simp only [LinearMap.det_comp]
      ring
    refine ⟨R, hQ, ?_⟩
    rw [hEq, hR, mul_neg_one]
    exact neg_pos.mpr hNeg

end

end Uniruledness.AbelianCover

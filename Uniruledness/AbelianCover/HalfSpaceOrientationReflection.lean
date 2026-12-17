import Uniruledness.AbelianCover.HalfSpaceInteriorCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! A reflection tangent to the boundary reverses orientation
while fixing the first coordinate of the half-space model. -/

namespace Uniruledness.AbelianCover

open Function Module Set Submodule
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- In dimension at least two the half-space has a smooth orientation
reflection which preserves the boundary coordinate. -/
theorem exists_halfSpace_orientation_reflection {d : ℕ} [NeZero d] (hd : 1 < d) :
    ∃ R : EuclideanHalfSpace d ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ EuclideanHalfSpace d,
      ∃ L : Euc d ≃L[ℝ] Euc d, L.toLinearMap.det = -1 ∧
        (∀ y, (R y).val = L y.val) ∧ ∀ x, L x 0 = x 0 := by
  let i : Fin d := ⟨1, hd⟩
  let v := EuclideanSpace.single i (1 : ℝ)
  have hV : ‖v‖ = 1 := by simp [v]
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hV]; exact one_ne_zero)
  have hi : i ≠ 0 := by
    intro h
    exact Nat.one_ne_zero (congrArg Fin.val h)
  have hv₀ : v 0 = 0 := by simp [v, EuclideanSpace.single, hi.symm]
  let K := (ℝ ∙ v)ᗮ
  let L := K.reflection.toContinuousLinearEquiv
  have hDet : L.toLinearMap.det = -1 := by
    change K.reflection.toLinearMap.det = -1
    rw [det_reflection, show finrank ℝ Kᗮ = 1 from by
      dsimp [K]
      rw [orthogonal_orthogonal, finrank_span_singleton hv], pow_one]
  have hFix (x : Euc d) : L x 0 = x 0 := by
    change (((ℝ ∙ v)ᗮ).reflection x) 0 = x 0
    rw [reflection_orthogonal_apply, reflection_singleton_apply, hV]
    simp [hv₀]
  have hFixInv (x : Euc d) : L.symm x 0 = x 0 := by
    simpa only [L.apply_symm_apply] using (hFix (L.symm x)).symm
  let r (y : EuclideanHalfSpace d) : EuclideanHalfSpace d :=
    ⟨L y.val, (hFix y.val).symm ▸ y.property⟩
  let s (y : EuclideanHalfSpace d) : EuclideanHalfSpace d :=
    ⟨L.symm y.val, (hFixInv y.val).symm ▸ y.property⟩
  have hrEq : (𝓡∂ d).symm ∘ L ∘ (𝓡∂ d) = r :=
    funext fun y => (𝓡∂ d).left_inv (r y)
  have hsEq : (𝓡∂ d).symm ∘ L.symm ∘ (𝓡∂ d) = s :=
    funext fun y => (𝓡∂ d).left_inv (s y)
  have hr : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ r := hrEq ▸
    (𝓡∂ d).contMDiffOn_symm.comp_contMDiff (L.contDiff.contMDiff.comp (𝓡∂ d).contMDiff)
      (fun y => mem_range_self (r y))
  have hs : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ s := hsEq ▸
    (𝓡∂ d).contMDiffOn_symm.comp_contMDiff (L.symm.contDiff.contMDiff.comp (𝓡∂ d).contMDiff)
      (fun y => mem_range_self (s y))
  let R : EuclideanHalfSpace d ≃ₘ^∞⟮𝓡∂ d, 𝓡∂ d⟯ EuclideanHalfSpace d :=
    { toFun := r
      invFun := s
      left_inv := fun y => Subtype.ext (L.symm_apply_apply y.val)
      right_inv := fun y => Subtype.ext (L.apply_symm_apply y.val)
      contMDiff_toFun := hr
      contMDiff_invFun := hs }
  exact ⟨R, L, hDet, fun _ => rfl, hFix⟩

end

end Uniruledness.AbelianCover

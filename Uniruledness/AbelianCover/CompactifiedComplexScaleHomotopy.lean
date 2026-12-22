import Uniruledness.AbelianCover.TwoDiskSphereGluing

/-! Positive complex dilations are freely homotopic to the
identity on the compactified plane. Their ordinary and inverse
affine expressions are recorded for marked sphere gluing. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology
open scoped unitInterval OnePoint

noncomputable section

private abbrev D := closedBall (0 : ℂ) 1

/-- A positive dilation of the affine plane extends through
infinity and is homotopic to the identity on the compact sphere. -/
theorem exists_complexSphere_scale_homotopy (c : ℝ) (hc : 0 < c) :
    ∃ H : C(I × OnePoint ℂ, OnePoint ℂ),
      (∀ z, H (0, z) = z) ∧
      (∀ z : D, H (1, wallSphereDiskChart 0 z) = ((c • z.val : ℂ) : OnePoint ℂ)) ∧
      ∀ z : D, H (1, wallSphereDiskChart 1 z) = complexSphereInverseAffineChart (c⁻¹ • z.val) := by
  let α (t : I) := 1 - t.val + t.val * c
  have hα (t : I) : 0 < α t := by
    by_cases ht : t.val = 0
    · simp [α, ht]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
        (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht)) hc)
  have hαC : Continuous α := (continuous_const.sub continuous_subtype_val).add
    (continuous_subtype_val.mul continuous_const)
  let F : C(I × D, OnePoint ℂ) :=
    ⟨fun z => ((α z.1 • z.2.val : ℂ) : OnePoint ℂ),
      OnePoint.continuous_coe.comp ((hαC.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))⟩
  let G : C(I × D, OnePoint ℂ) :=
    ⟨fun z => complexSphereInverseAffineChart ((α z.1)⁻¹ • z.2.val),
      complexSphereInverseAffineChart.continuous.comp
        (((hαC.inv₀ fun t => (hα t).ne').comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))⟩
  have hEq (t : I) (z : Circle) : F (t, exceptionalWallLeftBoundary z) = G (t, exceptionalWallRightBoundary z) := by
    change ((α t • z.val : ℂ) : OnePoint ℂ) =
      complexSphereInverseAffineChart ((α t)⁻¹ • z.val⁻¹)
    have hz : z.val ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.property]; exact one_ne_zero)
    have hA : α t ≠ 0 := (hα t).ne'
    have hNZ : ((α t)⁻¹ • z.val⁻¹ : ℂ) ≠ 0 := smul_ne_zero (inv_ne_zero hA) (inv_ne_zero hz)
    rw [complexSphereInverseAffineChart_apply, ite_eq_right hNZ]
    apply congrArg ((↑) : ℂ → OnePoint ℂ)
    simp only [Complex.real_smul, Complex.ofReal_inv, mul_inv_rev, inv_inv]
    exact mul_comm _ _
  obtain ⟨H, hF, hG⟩ := exists_twoDiskSphere_map_family F G hEq
  have hα₀ : α 0 = 1 := by norm_num [α]
  have hα₁ : α 1 = c := by norm_num [α]
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    rcases wallSphereDiskChart_cover z with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [hF]
      change ((α 0 • w.val : ℂ) : OnePoint ℂ) = (w.val : OnePoint ℂ)
      rw [hα₀, one_smul]
    · rw [hG]
      change complexSphereInverseAffineChart ((α 0)⁻¹ • w.val) = complexSphereInverseAffineChart w.val
      rw [hα₀, inv_one, one_smul]
  · intro z
    rw [hF]
    change ((α 1 • z.val : ℂ) : OnePoint ℂ) = _
    rw [hα₁]
  · intro z
    rw [hG]
    change complexSphereInverseAffineChart ((α 1)⁻¹ • z.val) = _
    rw [hα₁]

end

end Uniruledness.AbelianCover

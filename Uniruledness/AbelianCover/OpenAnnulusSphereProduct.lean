import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homeomorph.Lemmas

/-! Polar coordinates identify an open annulus with a
sphere times its open radial interval. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The annulus of norms between two radii has continuous
radial coordinates away from the origin. -/
def openAnnulusHomeomorphSphereProd {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    {x : E | ‖x‖ ∈ Ioo r R} ≃ₜ sphere (0 : E) R × Ioo r R := by
  let A : Set E := {x : E | ‖x‖ ∈ Ioo r R}
  have hRpos := hr.trans_lt hR
  have hPos (x : A) : 0 < ‖x.val‖ := hr.trans_lt x.property.1
  let F (x : A) : E := (R / ‖x.val‖) • x.val
  have hF (x : A) : ‖F x‖ = R := by
    change ‖(R / ‖x.val‖) • x.val‖ = R
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hRpos (hPos x)),
      div_mul_cancel₀ _ (hPos x).ne']
  let G (z : sphere (0 : E) R × Ioo r R) : E := (z.2.val / R) • z.1.val
  have hG (z : sphere (0 : E) R × Ioo r R) : ‖G z‖ = z.2.val := by
    change ‖(z.2.val / R) • z.1.val‖ = z.2.val
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hr.trans_lt z.2.property.1) hRpos),
      mem_sphere_zero_iff_norm.mp z.1.property, div_mul_cancel₀ _ hRpos.ne']
  refine {
    toFun := fun x => (⟨F x, mem_sphere_zero_iff_norm.mpr (hF x)⟩, ⟨‖x.val‖, x.property⟩)
    invFun := fun z => ⟨G z, show ‖G z‖ ∈ Ioo r R by rw [hG]; exact z.2.property⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change (‖x.val‖ / R) • ((R / ‖x.val‖) • x.val) = x.val
    rw [smul_smul, show ‖x.val‖ / R * (R / ‖x.val‖) = 1 by field_simp [(hPos x).ne', hRpos.ne'],
      one_smul]
  · intro z
    apply Prod.ext
    · apply Subtype.ext
      change (R / ‖G z‖) • ((z.2.val / R) • z.1.val) = z.1.val
      rw [hG, smul_smul, show R / z.2.val * (z.2.val / R) = 1 by
        field_simp [(hr.trans_lt z.2.property.1).ne', hRpos.ne'], one_smul]
    · exact Subtype.ext (hG z)
  · have hNorm : Continuous (fun x : A => ‖x.val‖) := continuous_norm.comp continuous_subtype_val
    have hFC : Continuous F :=
      (continuous_const.div hNorm (fun x => (hPos x).ne')).smul continuous_subtype_val
    exact (hFC.subtype_mk _).prodMk (hNorm.subtype_mk _)
  · have hGC : Continuous G :=
      (((continuous_subtype_val.comp continuous_snd).div_const R)).smul
        (continuous_subtype_val.comp continuous_fst)
    exact hGC.subtype_mk _

end

end Uniruledness.AbelianCover

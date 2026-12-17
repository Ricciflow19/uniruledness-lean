import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The unit round sphere in scaled stereographic coordinates. -/

namespace Uniruledness.AbelianCover

open Metric Real
open scoped ContDiff InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

/-- Inverse stereographic coordinates, with the input scaled to give
the round conformal factor `4 / (1 + ‖x‖²)²`. -/
def scaledStereographicEmbedding (v : E) (x : PoleOrthogonal v) : E :=
  EuclideanGeometry.inversion v (Real.sqrt 2) (x : E)

private theorem scaledStereo_dist_sq {v : E} (hv : ‖v‖ = 1) (x : PoleOrthogonal v) :
    dist (x : E) v ^ 2 = ‖x‖ ^ 2 + 1 := by
  have hX : ⟪(x : E), v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.2
  rw [dist_eq_norm, norm_sub_sq_real, hX, mul_zero, sub_zero, hv, one_pow]
  rfl

private theorem scaledStereo_ne_pole {v : E} (hv : ‖v‖ = 1) (x : PoleOrthogonal v) : (x : E) ≠ v := by
  intro h
  have hD := scaledStereo_dist_sq hv x
  rw [h, dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hD
  linarith [sq_nonneg ‖x‖]

private theorem scaledStereo_factor {v : E} (hv : ‖v‖ = 1) (x : PoleOrthogonal v) :
    (Real.sqrt 2 / dist (x : E) v)^2 = 2 / (‖x‖^2 + 1) := by
  rw [div_pow, Real.sq_sqrt (by norm_num), scaledStereo_dist_sq hv x]

/-- This embedding agrees with the scaled inverse chart of the unit sphere. -/
theorem scaledStereographicEmbedding_eq_stereoInvFun {v : E} (hv : ‖v‖ = 1) (x : PoleOrthogonal v) :
    scaledStereographicEmbedding v x = (stereoInvFun hv ((2 : ℝ) • x) : E) := by
  let d : ℝ := ‖x‖^2 + 1
  have hd : 0 < d := by dsimp [d]; positivity
  rw [scaledStereographicEmbedding, EuclideanGeometry.inversion_def]
  change ((Real.sqrt 2 / dist (x : E) v)^2) • ((x : E) - v) + v = (stereoInvFun hv ((2 : ℝ) • x) : E)
  rw [scaledStereo_factor hv x, stereoInvFun_apply]
  change (2 / d) • ((x : E) - v) + v =
    (‖(2 : ℝ) • x‖^2 + 4)⁻¹ • ((4 : ℝ) • ((2 : ℝ) • (x : E)) + (‖(2 : ℝ) • x‖^2 - 4) • v)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hD : (2 * ‖x‖)^2 + 4 = 4 * d := by dsimp [d]; ring
  have hX : (4 * d)⁻¹ * (4 * 2) = 2 / d := by field_simp [hd.ne']
  have hV : (4 * d)⁻¹ * ((2 * ‖x‖)^2 - 4) = 1 - 2 / d := by
    field_simp [hd.ne']
    dsimp [d]
    ring
  simp only [hD, smul_add, smul_smul, hX, hV]
  rw [smul_sub, sub_smul, one_smul]
  abel

theorem scaledStereographicEmbedding_norm {v : E} (hv : ‖v‖ = 1) (x : PoleOrthogonal v) :
    ‖scaledStereographicEmbedding v x‖ = 1 := by
  rw [scaledStereographicEmbedding_eq_stereoInvFun hv x]
  exact mem_sphere_zero_iff_norm.mp (stereoInvFun hv ((2 : ℝ) • x)).property

theorem scaledStereographicEmbedding_contDiff {v : E} (hv : ‖v‖ = 1) :
    ContDiff ℝ ∞ (scaledStereographicEmbedding v) := by
  exact contDiff_const.inversion contDiff_const (PoleOrthogonal v).subtypeL.contDiff (scaledStereo_ne_pole hv)

/-- The squared conformal factor of the derivative gives the round metric. -/
theorem scaledStereographicEmbedding_fderiv_inner {v : E} (hv : ‖v‖ = 1) (x u w : PoleOrthogonal v) :
    ⟪fderiv ℝ (scaledStereographicEmbedding v) x u, fderiv ℝ (scaledStereographicEmbedding v) x w⟫_ℝ =
      (4 / (‖x‖^2 + 1)^2) * ⟪u, w⟫_ℝ := by
  let R := (ℝ ∙ ((x : E) - v))ᗮ.reflection
  have h := (EuclideanGeometry.hasFDerivAt_inversion (R := Real.sqrt 2) (scaledStereo_ne_pole hv x)).comp x
    (PoleOrthogonal v).subtypeL.hasFDerivAt
  have hD : fderiv ℝ (scaledStereographicEmbedding v) x =
      ((Real.sqrt 2 / dist (x : E) v)^2 • (R : E →L[ℝ] E)).comp (PoleOrthogonal v).subtypeL := h.fderiv
  rw [hD]
  change ⟪(Real.sqrt 2 / dist (x : E) v)^2 • R (u : E),
    (Real.sqrt 2 / dist (x : E) v)^2 • R (w : E)⟫_ℝ = _
  rw [real_inner_smul_left, real_inner_smul_right, R.inner_map_map, scaledStereo_factor hv x]
  change (2 / (‖x‖^2 + 1)) * ((2 / (‖x‖^2 + 1)) * ⟪u, w⟫_ℝ) = _
  field_simp [show ‖x‖^2 + 1 ≠ 0 by positivity]
  ring

/-- The derivative of the sphere chart lies in the tangent hyperplane. -/
theorem scaledStereographicEmbedding_fderiv_orthogonal {v : E} (hv : ‖v‖ = 1) (x u : PoleOrthogonal v) :
    ⟪scaledStereographicEmbedding v x, fderiv ℝ (scaledStereographicEmbedding v) x u⟫_ℝ = 0 := by
  have h := (((scaledStereographicEmbedding_contDiff hv).differentiable (by simp) x).hasFDerivAt.norm_sq).fderiv
  have hConst : (fun y => ‖scaledStereographicEmbedding v y‖^2) = fun _ => 1 := by
    funext y
    rw [scaledStereographicEmbedding_norm hv, one_pow]
  have hZero : fderiv ℝ (fun _ : PoleOrthogonal v => (1 : ℝ)) x = 0 := (hasFDerivAt_const (1 : ℝ) x).fderiv
  rw [hConst, hZero] at h
  have hEval := congrArg (fun A : PoleOrthogonal v →L[ℝ] ℝ => A u) h
  simp only [zero_apply, two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hEval
  linarith

end

end Uniruledness.AbelianCover

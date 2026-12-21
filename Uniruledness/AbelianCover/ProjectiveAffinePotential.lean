import Uniruledness.AbelianCover.AnalyticComplexPotential
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strict positivity of the standard affine projective potential
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local instance projectiveRealInnerProductSpace : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The squared homogeneous norm of the affine representative `(1,x)`. -/
def projectiveAffineNorm (x : E) : ℝ := 1 + ‖x‖ ^ 2

theorem projectiveAffineNorm_pos (x : E) : 0 < projectiveAffineNorm x := by
  unfold projectiveAffineNorm
  positivity

theorem projectiveAffineNorm_smooth : ContDiff ℝ ∞ (projectiveAffineNorm : E → ℝ) := by
  exact contDiff_const.add (contDiff_norm_sq ℝ)

private theorem projectiveAffineNorm_hasFDerivAt (x : E) :
    HasFDerivAt projectiveAffineNorm ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasFDerivAt_const (c := (1 : ℝ)) x).add (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
  convert h using 1
  · rfl
  · ext v
    simp [two_smul, two_nsmul]

/-- The logarithmic affine projective potential. -/
def projectiveAffinePotential (x : E) : ℝ := Real.log (projectiveAffineNorm x)

theorem projectiveAffinePotential_smooth : ContDiff ℝ ∞ (projectiveAffinePotential : E → ℝ) :=
  projectiveAffineNorm_smooth.log (fun x => (projectiveAffineNorm_pos x).ne')

private theorem projectiveAffinePotential_fderiv_apply (x u : E) :
    fderiv ℝ projectiveAffinePotential x u = 2 * ⟪x,u⟫_ℝ / projectiveAffineNorm x := by
  have h := (projectiveAffineNorm_hasFDerivAt x).log (projectiveAffineNorm_pos x).ne'
  rw [show fderiv ℝ projectiveAffinePotential x = (projectiveAffineNorm x)⁻¹ • (2 : ℝ) • innerSL ℝ x from h.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

set_option maxHeartbeats 4000000 in
private theorem projectiveAffinePotential_hessian_diag (x u : E) :
    fderiv ℝ (fderiv ℝ projectiveAffinePotential) x u u =
      2 * ‖u‖ ^ 2 / projectiveAffineNorm x - 4 * ⟪x,u⟫_ℝ ^ 2 / projectiveAffineNorm x ^ 2 := by
  have hSmooth : ContDiffAt ℝ 2 (projectiveAffinePotential : E → ℝ) x :=
    projectiveAffinePotential_smooth.contDiffAt.of_le (by simp)
  let L := ContinuousLinearMap.apply ℝ ℝ u
  have hEval := L.hasFDerivAt.comp x
    (contDiffAt_fderiv_complexPotential hSmooth).differentiableAt_one.hasFDerivAt
  have hEval' : fderiv ℝ (fun y => fderiv ℝ projectiveAffinePotential y u) x u =
      fderiv ℝ (fderiv ℝ projectiveAffinePotential) x u u := by
    have h := congrArg (fun D : E →L[ℝ] ℝ => D u) hEval.fderiv
    exact h
  rw [← hEval']
  have hFun : (fun y => fderiv ℝ projectiveAffinePotential y u) =
      fun y => 2 * (innerSL ℝ u) y * (projectiveAffineNorm y)⁻¹ := by
    funext y
    rw [projectiveAffinePotential_fderiv_apply, innerSL_apply_apply, real_inner_comm u y, div_eq_mul_inv]
  have hInv := (hasDerivAt_inv (projectiveAffineNorm_pos x).ne').comp_hasFDerivAt x
    (projectiveAffineNorm_hasFDerivAt x)
  have hDeriv := (((innerSL ℝ u).hasFDerivAt (x := x)).const_mul (2 : ℝ)).mul hInv
  have hD := hDeriv.fderiv
  change fderiv ℝ (fun y => 2 * (innerSL ℝ u) y * (projectiveAffineNorm y)⁻¹) x = _ at hD
  rw [hFun, hD]
  simp only [Function.comp_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, real_inner_comm x u]
  field_simp [(projectiveAffineNorm_pos x).ne']
  ring

set_option maxHeartbeats 5000000 in
/-- The conjugate differential of the affine projective potential is
strictly positive on every nonzero complex tangent line. -/
theorem projectiveAffinePotential_complexLine_pos (x u : E) (hu : u ≠ 0) :
    extDeriv (complexPotentialOneForm projectiveAffinePotential) x ![u, Complex.I • u] > 0 := by
  have hSmooth : ContDiffAt ℝ 2 (projectiveAffinePotential : E → ℝ) x :=
    projectiveAffinePotential_smooth.contDiffAt.of_le (by simp)
  rw [extDeriv_complexPotentialOneForm_apply hSmooth]
  have hJ : Complex.I • (Complex.I • u) = -u := by rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hJ, map_neg, sub_neg_eq_add, projectiveAffinePotential_hessian_diag, projectiveAffinePotential_hessian_diag]
  have hNorm : ‖Complex.I • u‖ = ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hRe : ⟪x,u⟫_ℝ = (⟪x,u⟫_ℂ).re := real_inner_eq_re_inner ℂ x u
  have hIm : ⟪x,Complex.I • u⟫_ℝ = -(⟪x,u⟫_ℂ).im := by
    rw [real_inner_eq_re_inner ℂ, inner_smul_right]
    exact Complex.I_mul_re _
  rw [hNorm, hRe, hIm]
  have hBound : (⟪x,u⟫_ℂ).re ^ 2 + (⟪x,u⟫_ℂ).im ^ 2 ≤ ‖x‖ ^ 2 * ‖u‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg ⟪x,u⟫_ℂ) (mul_nonneg (norm_nonneg x) (norm_nonneg u))).mpr
      (norm_inner_le_norm (𝕜 := ℂ) x u)
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow] at h
    nlinarith only [h]
  have hN := projectiveAffineNorm_pos x
  have hU : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hEq : 2 * ‖u‖ ^ 2 / projectiveAffineNorm x - 4 * (-(⟪x,u⟫_ℂ).im) ^ 2 / projectiveAffineNorm x ^ 2 +
      (2 * ‖u‖ ^ 2 / projectiveAffineNorm x - 4 * (⟪x,u⟫_ℂ).re ^ 2 / projectiveAffineNorm x ^ 2) =
      4 * (projectiveAffineNorm x * ‖u‖ ^ 2 - ((⟪x,u⟫_ℂ).re ^ 2 + (⟪x,u⟫_ℂ).im ^ 2)) /
        projectiveAffineNorm x ^ 2 := by
    field_simp [hN.ne']
    ring
  rw [hEq]
  have hDiff : 0 < projectiveAffineNorm x * ‖u‖ ^ 2 - ((⟪x,u⟫_ℂ).re ^ 2 + (⟪x,u⟫_ℂ).im ^ 2) := by
    unfold projectiveAffineNorm
    nlinarith only [hU,hBound]
  exact div_pos (mul_pos (by norm_num) hDiff) (pow_pos hN _)

end

end Uniruledness.AbelianCover

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.RealDeriv
import Uniruledness.AbelianCover.DolbeaultSolutionCurvaturePotential

/-!
# The plane Dolbeault derivative in polar coordinates
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped ComplexConjugate

noncomputable section

def planePolarPhase (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * I)

theorem planePolar_eq (r θ : ℝ) : Complex.polarCoord.symm (r, θ) = (r : ℂ) * planePolarPhase θ := by
  simp only [Complex.polarCoord_symm_apply, planePolarPhase, exp_mul_I, ofReal_cos, ofReal_sin]

theorem hasDerivAt_planePolar_radius (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.polarCoord.symm (s, θ)) (planePolarPhase θ) r := by
  simp only [planePolar_eq]
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 r := ofRealCLM.hasFDerivAt.hasDerivAt
  simpa only [one_mul] using h.mul_const (planePolarPhase θ)

set_option maxHeartbeats 2500000 in
theorem hasDerivAt_planePolar_angle (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.polarCoord.symm (r, s))
      (I * Complex.polarCoord.symm (r, θ)) θ := by
  have hc : HasDerivAt (fun s : ℝ => (Real.cos s : ℂ)) (-(Real.sin θ : ℂ)) θ := by
    simpa only [ofReal_neg] using (Real.hasDerivAt_cos θ).ofReal_comp
  have hs : HasDerivAt (fun s : ℝ => (Real.sin s : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have h : HasDerivAt (fun s : ℝ => (r : ℂ) * ((Real.cos s : ℂ) + (Real.sin s : ℂ) * I))
      ((r : ℂ) * (-(Real.sin θ : ℂ) + (Real.cos θ : ℂ) * I)) θ :=
    (hc.add (hs.mul_const I)).const_mul (r : ℂ)
  simp only [Complex.polarCoord_symm_apply, Prod.fst, Prod.snd]
  convert h using 1
  linear_combination (r * (Real.sin θ : ℂ)) * I_mul_I

set_option backward.isDefEq.respectTransparency false in
private theorem antiRealDerivative_mul (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z + I * D (I * z) = star z * (D 1 + I * D I) := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    simpa only [real_smul, mul_one] using (re_add_im z).symm
  have hIz : I * z = (-z.im) • (1 : ℂ) + z.re • I := by
    apply Complex.ext <;> simp [real_smul, mul_re, mul_im]
  have hc : star z = (z.re : ℂ) - (z.im : ℂ) * I := by
    apply Complex.ext <;> simp [sub_re, sub_im, mul_re, mul_im]
  have hDz : D z = (z.re : ℂ) * D 1 + (z.im : ℂ) * D I := by
    conv_lhs => rw [hz]
    rw [D.map_add, D.map_smul, D.map_smul]
    rfl
  rw [hIz, map_add, map_smul, map_smul, hc, hDz]
  simp only [real_smul, ofReal_neg]
  linear_combination (z.im : ℂ) * D I * I_mul_I

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Multiplying the plane Cauchy kernel by the polar Jacobian turns
the antiholomorphic derivative into a radial derivative plus an
angular derivative. -/
theorem planeDolbeaultCauchyKernel_polar {f : ℂ → ℂ} {r θ : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ f (Complex.polarCoord.symm (r, θ))) :
    (r : ℂ) * (Complex.polarCoord.symm (r, θ))⁻¹ *
        antiHolomorphicFunctionDifferential f 1 (Complex.polarCoord.symm (r, θ)) =
      deriv (fun s : ℝ => f (Complex.polarCoord.symm (s, θ))) r +
        (I / (r : ℂ)) * deriv (fun s : ℝ => f (Complex.polarCoord.symm (r, s))) θ := by
  let z := Complex.polarCoord.symm (r, θ)
  let D := fderiv ℝ f z
  let e := planePolarPhase θ
  have hR : deriv (fun s : ℝ => f (Complex.polarCoord.symm (s, θ))) r = D e :=
    (hf.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_planePolar_radius r θ)).deriv
  have hθ : deriv (fun s : ℝ => f (Complex.polarCoord.symm (r, s))) θ = D (I * z) :=
    (hf.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_planePolar_angle r θ)).deriv
  have he : ‖e‖ = 1 := norm_exp_ofReal_mul_I θ
  have he₀ : e ≠ 0 := exp_ne_zero _
  have hr₀ : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have heInv : e⁻¹ = star e := by
    have hSq : normSq e = 1 := by rw [normSq_eq_norm_sq, he, one_pow]
    apply (mul_right_cancel₀ he₀)
    rw [inv_mul_cancel₀ he₀, mul_comm (star e) e]
    change 1 = e * (starRingEnd ℂ) e
    rw [mul_conj, hSq, ofReal_one]
  have hz : z = (r : ℂ) * e := planePolar_eq r θ
  have hIZ : I * z = r • (I * e) := by rw [hz, real_smul]; ring
  rw [hR, hθ]
  change (r : ℂ) * z⁻¹ * (D 1 + I * D (I • (1 : ℂ))) = D e + (I / (r : ℂ)) * D (I * z)
  rw [smul_eq_mul, mul_one, hIZ, D.map_smul, real_smul, hz]
  calc
    _ = e⁻¹ * (D 1 + I * D I) := by
      field_simp [hr₀, he₀]
    _ = _ := by
      rw [heInv, ← antiRealDerivative_mul]
      field_simp [hr₀]

end

end Uniruledness.AbelianCover

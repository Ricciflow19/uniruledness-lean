import Uniruledness.AbelianCover.ComplexAnnulusStokes
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-!
# Real one-forms on the complex plane in complex coefficients
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

/-- The complex coefficient `θ(1) - i θ(i)` of a real covector on the complex plane. -/
def realCovectorComplexCoefficient : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.apply ℝ ℝ Complex.I)

private theorem realCovectorComplexCoefficient_apply (θ : ℂ →L[ℝ] ℝ) :
    realCovectorComplexCoefficient θ = (θ 1 : ℂ) - Complex.I * (θ Complex.I : ℂ) := by
  simp only [realCovectorComplexCoefficient, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, _root_.smul_apply, _root_.sub_apply, Complex.ofRealCLM_apply, smul_eq_mul]

/-- Recovering a real covector amounts to taking the real part of the
product with its complex coefficient. -/
theorem realCovectorComplexCoefficient_real_mul (θ : ℂ →L[ℝ] ℝ) (v : ℂ) :
    (realCovectorComplexCoefficient θ * v).re = θ v := by
  have hVec : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_rhs => rw [hVec]
  rw [realCovectorComplexCoefficient_apply, map_add, map_smul, map_smul]
  simp [Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

/-- A complex-linear change of coordinate multiplies the real
covector's complex coefficient by its complex derivative. -/
theorem realCovectorComplexCoefficient_comp (θ : ℂ →L[ℝ] ℝ) (L : ℂ →L[ℂ] ℂ) :
    realCovectorComplexCoefficient (θ.comp (L.restrictScalars ℝ)) =
      realCovectorComplexCoefficient θ * L 1 := by
  let a := realCovectorComplexCoefficient θ
  have hOne : (realCovectorComplexCoefficient (θ.comp (L.restrictScalars ℝ))).re = (a * L 1).re := by
    have h := realCovectorComplexCoefficient_real_mul (θ.comp (L.restrictScalars ℝ)) 1
    rw [mul_one] at h
    exact h.trans (realCovectorComplexCoefficient_real_mul θ (L 1)).symm
  have hI : (realCovectorComplexCoefficient (θ.comp (L.restrictScalars ℝ)) * Complex.I).re =
      ((a * L 1) * Complex.I).re := by
    rw [realCovectorComplexCoefficient_real_mul]
    change θ (L Complex.I) = _
    rw [← realCovectorComplexCoefficient_real_mul θ (L Complex.I)]
    have hLI : L Complex.I = Complex.I * L 1 := by
      simpa only [smul_eq_mul, mul_one] using L.map_smul Complex.I (1 : ℂ)
    rw [hLI]
    congr 1
    ring
  apply Complex.ext hOne
  simpa only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, neg_inj] using hI

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Taking the real part of the exterior derivative of the complex
coefficient computes the exterior derivative of the real covector. -/
theorem realCovectorComplexCoefficient_extDeriv {θ : ℂ → ℂ →L[ℝ] ℝ} {z : ℂ}
    (hθ : DifferentiableAt ℝ θ z) :
    (complexFormExteriorDerivative (fderiv ℝ (realCovectorComplexCoefficient ∘ θ) z)).re =
      extDeriv (fun w => ofSubsingleton ℝ ℂ ℝ 0 (θ w)) z ![1, Complex.I] := by
  let A := fderiv ℝ θ z
  let L := (ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  let Θ (w : ℂ) := L (θ w)
  have hΘ : DifferentiableAt ℝ Θ z := L.differentiableAt.comp z hθ
  have hD : fderiv ℝ (realCovectorComplexCoefficient ∘ θ) z = realCovectorComplexCoefficient.comp A :=
    (realCovectorComplexCoefficient.hasFDerivAt.comp z hθ.hasFDerivAt).fderiv
  have hEval (u : ℂ) : HasFDerivAt (fun w => Θ w (fun _ => u))
      ((ContinuousLinearMap.apply ℝ ℝ u).comp A) z :=
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hθ.hasFDerivAt
  have h0 : (0 : Fin 2).removeNth ![(1 : ℂ), Complex.I] = fun _ => Complex.I := by
    funext t
    fin_cases t
    rfl
  have h1 : (1 : Fin 2).removeNth ![(1 : ℂ), Complex.I] = fun _ => (1 : ℂ) := by
    funext t
    fin_cases t
    rfl
  change _ = extDeriv Θ z ![(1 : ℂ), Complex.I]
  rw [hD, complexFormExteriorDerivative, extDeriv_apply hΘ, Fin.sum_univ_two, h0, h1,
    (hEval Complex.I).fderiv, (hEval 1).fderiv]
  change (Complex.I * realCovectorComplexCoefficient (A 1) - realCovectorComplexCoefficient (A Complex.I)).re =
    (-1 : ℤ) ^ (0 : ℕ) • A 1 Complex.I + (-1 : ℤ) ^ (1 : ℕ) • A Complex.I 1
  rw [Complex.sub_re, mul_comm Complex.I, realCovectorComplexCoefficient_real_mul]
  have hR := realCovectorComplexCoefficient_real_mul (A Complex.I) 1
  rw [mul_one] at hR
  rw [hR]
  simp [sub_eq_add_neg]

end

end Uniruledness.AbelianCover

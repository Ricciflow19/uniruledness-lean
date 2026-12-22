import Uniruledness.AbelianCover.ComplexPotentialDolbeaultDifferential
import Uniruledness.AbelianCover.DolbeaultSolutionCurvaturePotential

/-!
# The Cauchy–Riemann condition in complex coordinate spaces
-/

namespace Uniruledness.AbelianCover

open Complex

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  {f : E → ℂ} {x : E}

/-- The antiholomorphic differential of a complex differentiable
function vanishes. -/
theorem antiHolomorphicFunctionDifferential_eq_zero_of_differentiableAt
    (hf : DifferentiableAt ℂ f x) (v : E) : antiHolomorphicFunctionDifferential f v x = 0 := by
  rw [antiHolomorphicFunctionDifferential, hf.fderiv_restrictScalars ℝ]
  change fderiv ℂ f x v + I * fderiv ℂ f x (I • v) = 0
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, I_mul_I]
  ring

/-- Vanishing of the antiholomorphic differential makes the real
derivative complex-linear. -/
theorem differentiableAt_complex_of_antiHolomorphicFunctionDifferential_eq_zero
    (hf : DifferentiableAt ℝ f x)
    (hZero : ∀ v : E, antiHolomorphicFunctionDifferential f v x = 0) :
    DifferentiableAt ℂ f x := by
  let D := fderiv ℝ f x
  have hI (v : E) : D (I • v) = I • D v := by
    have h : D v + I * D (I • v) = 0 := hZero v
    rw [smul_eq_mul]
    calc
      D (I • v) = I * D v - I * (D v + I * D (I • v)) := by
        rw [mul_add, ← mul_assoc, I_mul_I]
        ring
      _ = _ := by rw [h, mul_zero, sub_zero]
  let L := complexLinearOfCommutesI D hI
  have hL : HasFDerivAt f L x := by
    rw [hasFDerivAt_iff_isLittleO]
    have hReal := hasFDerivAt_iff_isLittleO.mp hf.hasFDerivAt
    exact hReal
  exact hL.differentiableAt

end

end Uniruledness.AbelianCover

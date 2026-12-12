import Mathlib.Algebra.BigOperators.Pi
import Uniruledness.AbelianCover.DolbeaultSolutionCurvaturePotential

/-!
# Checking antiholomorphic covectors in complex coordinates
-/

namespace Uniruledness.AbelianCover

open Complex
open scoped ComplexConjugate

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private theorem complexScalar_decompose (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (I • v) := by
  calc
    z • v = ((z.re : ℂ) + (z.im : ℂ) * I) • v := congrArg (· • v) (re_add_im z).symm
    _ = (z.re : ℂ) • v + (z.im : ℂ) • (I • v) := by rw [add_smul, mul_smul]
    _ = _ := congrArg₂ (· + ·) (IsScalarTower.algebraMap_smul ℂ z.re v)
      (IsScalarTower.algebraMap_smul ℂ z.im (I • v))

private def antiPart (L : E →L[ℝ] ℂ) (v : E) : ℂ :=
  L v + I * L (I • v)

private theorem antiPart_add (L : E →L[ℝ] ℂ) (u v : E) :
    antiPart L (u + v) = antiPart L u + antiPart L v := by
  simp only [antiPart, smul_add, map_add]
  ring

private theorem antiPart_real_smul (L : E →L[ℝ] ℂ) (r : ℝ) (v : E) :
    antiPart L (r • v) = (r : ℂ) * antiPart L v := by
  have hComm : I • (r • v) = r • (I • v) := smul_comm I r v
  simp only [antiPart, hComm, map_smul, real_smul]
  ring

private theorem antiPart_I_smul (L : E →L[ℝ] ℂ) (v : E) :
    antiPart L (I • v) = -I * antiPart L v := by
  simp only [antiPart, ← mul_smul I I, I_mul_I, neg_one_smul, map_neg]
  have hi : (-I) * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]
  rw [mul_add, ← mul_assoc (-I) I, hi, one_mul]
  ring

/-- The antiholomorphic part of a real-linear complex-valued
covector is conjugate-linear in the tangent vector. -/
def antiComplexLinearPart (L : E →L[ℝ] ℂ) : E →ₛₗ[starRingEnd ℂ] ℂ where
  toFun := antiPart L
  map_add' := antiPart_add L
  map_smul' z v := by
    have hStar : star z = (z.re : ℂ) - (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [sub_re, sub_im, mul_re, mul_im]
    change antiPart L (z • v) = star z * antiPart L v
    rw [complexScalar_decompose, antiPart_add, antiPart_real_smul, antiPart_real_smul, antiPart_I_smul, hStar]
    ring

theorem antiHolomorphicFunctionDifferential_add_direction (f : E → ℂ) (u v x : E) :
    antiHolomorphicFunctionDifferential f (u + v) x =
      antiHolomorphicFunctionDifferential f u x + antiHolomorphicFunctionDifferential f v x :=
  (antiComplexLinearPart (fderiv ℝ f x)).map_add u v

theorem antiHolomorphicFunctionDifferential_smul_direction (f : E → ℂ) (a : ℂ) (v x : E) :
    antiHolomorphicFunctionDifferential f (a • v) x =
      (starRingEnd ℂ) a • antiHolomorphicFunctionDifferential f v x :=
  (antiComplexLinearPart (fderiv ℝ f x)).map_smulₛₗ a v

@[simp]
theorem antiHolomorphicFunctionDifferential_zero_direction (f : E → ℂ) (x : E) :
    antiHolomorphicFunctionDifferential f 0 x = 0 :=
  (antiComplexLinearPart (fderiv ℝ f x)).map_zero

/-- Equality of conjugate-linear covectors on the standard complex
coordinate directions determines them on the full tangent space. -/
theorem antiComplexLinearPart_eq_of_coordinates {n : ℕ}
    (A B : (Fin n → ℂ) →ₛₗ[starRingEnd ℂ] ℂ)
    (h : ∀ j : Fin n, A (Pi.single j 1) = B (Pi.single j 1)) (v : Fin n → ℂ) :
    A v = B v := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  conv_rhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, LinearMap.map_smulₛₗ, h]

/-- A solution of the Dolbeault equation in all standard coordinate
directions solves the full covector equation. -/
theorem antiHolomorphicFunctionDifferential_eq_of_coordinates {n : ℕ}
    {g : (Fin n → ℂ) → ℂ} {α : (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] ℝ} (x : Fin n → ℂ)
    (h : ∀ j : Fin n, antiHolomorphicFunctionDifferential g (Pi.single j 1) x =
      antiHolomorphicCovectorPart α (Pi.single j 1) x) (v : Fin n → ℂ) :
    antiHolomorphicFunctionDifferential g v x = antiHolomorphicCovectorPart α v x :=
  antiComplexLinearPart_eq_of_coordinates
    (antiComplexLinearPart (fderiv ℝ g x)) (antiComplexLinearPart (ofRealCLM.comp (α x))) h v

end

end Uniruledness.AbelianCover

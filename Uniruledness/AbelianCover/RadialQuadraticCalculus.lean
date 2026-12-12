import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Ring

/-!
# Differentiation of quadratic radial functions
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quotient rule for two real-valued functions on a normed space. -/
theorem realHasFDerivAt_quotient {f g : E → ℝ} {x : E} {F G : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f F x) (hg : HasFDerivAt g G x) (hn : g x ≠ 0) :
    HasFDerivAt (fun y => f y / g y) ((g x)⁻¹ • F + (f x * (-(g x ^ 2)⁻¹)) • G) x := by
  have hi := (hasFDerivAt_inv hn).comp x hg
  have h := hf.fun_mul hi
  have hMaps : ((g x)⁻¹ • F + (f x * (-(g x ^ 2)⁻¹)) • G) =
      f x • (ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹) ∘SL G) + (g x)⁻¹ • F := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    ring
  rw [hMaps]
  simpa only [Function.comp_apply, div_eq_mul_inv] using h

variable {I : Type*} [Fintype I]

/-- The quadratic radial denominator for a conformal metric. -/
def quadraticRadialDenominator (a : ℝ) (x : I → ℝ) : ℝ := a + ∑ i, x i ^ 2

/-- The derivative of the quadratic radial denominator. -/
def quadraticRadialDenominatorDerivative (x : I → ℝ) : (I → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * x i) • ContinuousLinearMap.proj i

theorem quadraticRadialDenominator_hasFDerivAt (a : ℝ) (x : I → ℝ) :
    HasFDerivAt (quadraticRadialDenominator a) (quadraticRadialDenominatorDerivative x) x := by
  have h (i : I) : HasFDerivAt (fun y : I → ℝ => y i ^ 2)
      ((2 * x i) • (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ)) x := by
    simpa using ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  change HasFDerivAt (fun y => a + ∑ i, y i ^ 2) (quadraticRadialDenominatorDerivative x) x
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).const_add a

theorem quadraticRadialDenominatorDerivative_single [DecidableEq I] (x : I → ℝ) (i : I) :
    quadraticRadialDenominatorDerivative x (Pi.single i 1) = 2 * x i := by
  simp [quadraticRadialDenominatorDerivative, Pi.single_apply, mul_ite]

end

end Uniruledness.AbelianCover

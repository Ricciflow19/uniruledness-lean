import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Uniruledness.AbelianCover.ComplexRealDeterminant

/-!
# Change of variables for real top forms in charts
-/

namespace Uniruledness.AbelianCover

open MeasureTheory MeasureTheory.Measure
open scoped ContDiff Topology

noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype I] [DecidableEq I]
  {μ : Measure E} [IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pulling back a top form multiplies its evaluation on a fixed
basis by the determinant of the linear map. -/
theorem topForm_apply_linear (b : Module.Basis I ℝ E)
    (θ : E [⋀^I]→L[ℝ] ℝ) (A : E →L[ℝ] E) :
    θ (fun i => A (b i)) = A.det * θ b := by
  change θ.toAlternatingMap (A.toLinearMap ∘ b) = A.det * θ.toAlternatingMap b
  conv_lhs =>
    rw [AlternatingMap.eq_smul_basis_det b θ.toAlternatingMap]
  rw [smul_apply, Module.Basis.det_comp, Module.Basis.det_self, mul_one, smul_eq_mul]
  exact mul_comm _ _

/-- On an orientation-preserving change of charts, integrating
the top-form coefficients agrees on the source and target. -/
theorem integral_topForm_pullback_changeOfVariables (b : Module.Basis I ℝ E)
    (f : OpenPartialHomeomorph E E) (A : E → E →L[ℝ] E)
    (η θ : E → E [⋀^I]→L[ℝ] ℝ)
    (hDeriv : ∀ x ∈ f.source, HasFDerivAt f (A x) x)
    (hOrient : ∀ x ∈ f.source, 0 ≤ (A x).det)
    (hForm : ∀ x ∈ f.source, η x = (θ (f x)).compContinuousLinearMap (A x)) :
    (∫ x in f.source, η x b ∂μ) = ∫ y in f.target, θ y b ∂μ := by
  rw [integral_target_eq_integral_abs_det_fderiv_smul μ hDeriv]
  apply setIntegral_congr_fun f.open_source.measurableSet
  intro x hx
  change η x b = |(A x).det| • θ (f x) b
  rw [hForm x hx]
  change θ (f x) (fun i => A x (b i)) = |(A x).det| • θ (f x) b
  rw [topForm_apply_linear b, abs_of_nonneg (hOrient x hx), smul_eq_mul]

/-- Holomorphic coordinate changes preserve integration of real top
forms with the complex orientation. -/
theorem integral_topForm_pullback_holomorphic
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (b : Module.Basis I ℝ E) (f : OpenPartialHomeomorph E E) (A : E → E →L[ℂ] E)
    (η θ : E → E [⋀^I]→L[ℝ] ℝ)
    (hDeriv : ∀ x ∈ f.source, HasFDerivAt f (A x) x)
    (hForm : ∀ x ∈ f.source, η x = (θ (f x)).compContinuousLinearMap ((A x).restrictScalars ℝ)) :
    (∫ x in f.source, η x b ∂μ) = ∫ y in f.target, θ y b ∂μ := by
  apply integral_topForm_pullback_changeOfVariables b f (fun x => (A x).restrictScalars ℝ) η θ
    (fun x hx => (hDeriv x hx).restrictScalars ℝ) _ hForm
  intro x _
  change 0 ≤ ((A x).toLinearMap.restrictScalars ℝ).det
  rw [LinearMap.det_restrictScalars, complex_algebraNorm_eq_normSq]
  exact Complex.normSq_nonneg _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Forms that agree by pullback on a chart overlap have exterior
derivatives that agree by pullback on the same overlap. -/
theorem extDeriv_eq_pullback_on_chart {n : ℕ}
    (f : OpenPartialHomeomorph E E) (A : E → E →L[ℝ] E)
    (η θ : E → E [⋀^Fin n]→L[ℝ] ℝ) (x : E) (hx : x ∈ f.source)
    (hSmooth : ContDiffAt ℝ 2 f x) (hθ : DifferentiableAt ℝ θ (f x))
    (hDeriv : ∀ y ∈ f.source, HasFDerivAt f (A y) y)
    (hForm : ∀ y ∈ f.source, η y = (θ (f y)).compContinuousLinearMap (A y)) :
    extDeriv η x = (extDeriv θ (f x)).compContinuousLinearMap (A x) := by
  have hNear : η =ᶠ[𝓝 x] fun y => (θ (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
    filter_upwards [f.open_source.eventually_mem hx] with y hy
    rw [(hDeriv y hy).fderiv]
    exact hForm y hy
  rw [hNear.extDeriv_eq, extDeriv_pullback hθ hSmooth (by simp), (hDeriv x hx).fderiv]

/-- Integrating an exterior derivative on a holomorphic overlap is
independent of the choice of the source or target coordinates. -/
theorem integral_extDeriv_pullback_holomorphic {n : ℕ}
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (b : Module.Basis (Fin (n + 1)) ℝ E)
    (f : OpenPartialHomeomorph E E) (A : E → E →L[ℂ] E)
    (η θ : E → E [⋀^Fin n]→L[ℝ] ℝ)
    (hSmooth : ∀ x ∈ f.source, ContDiffAt ℂ 2 f x)
    (hθ : ∀ y ∈ f.target, DifferentiableAt ℝ θ y)
    (hDeriv : ∀ x ∈ f.source, HasFDerivAt f (A x) x)
    (hForm : ∀ x ∈ f.source, η x = (θ (f x)).compContinuousLinearMap ((A x).restrictScalars ℝ)) :
    (∫ x in f.source, extDeriv η x b ∂μ) = ∫ y in f.target, extDeriv θ y b ∂μ := by
  apply integral_topForm_pullback_holomorphic b f A _ _ hDeriv
  intro x hx
  exact extDeriv_eq_pullback_on_chart f (fun y => (A y).restrictScalars ℝ) η θ x hx
    ((hSmooth x hx).restrict_scalars ℝ) (hθ (f x) (f.map_source hx))
    (fun y hy => (hDeriv y hy).restrictScalars ℝ) hForm

end

end Uniruledness.AbelianCover

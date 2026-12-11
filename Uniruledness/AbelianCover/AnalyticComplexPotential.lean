import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Exterior derivatives of locally holomorphic real potentials
-/

namespace Uniruledness.AbelianCover

open Complex ContinuousAlternatingMap Filter
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

private def complexStructure : E →L[ℝ] E :=
  ((Complex.I • (1 : E →L[ℂ] E)) : E →L[ℂ] E).restrictScalars ℝ

/-- The real one-form `dᶜf = -df ∘ J` in complex linear coordinates. -/
def complexPotentialOneForm (f : E → ℝ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ 0 (-((fderiv ℝ f x).comp complexStructure))

private def imaginaryPotentialZeroForm (g : E → ℂ) (x : E) : E [⋀^Fin 0]→L[ℝ] ℝ :=
  constOfIsEmpty ℝ E (Fin 0) ((g x).im)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Cauchy–Riemann equations identify the conjugate differential of a
holomorphic real part with the exact differential of its imaginary part. -/
theorem complexPotentialOneForm_real_part_eq_exact {g : E → ℂ} {x : E}
    (h : DifferentiableAt ℂ g x) :
    complexPotentialOneForm (fun y => (g y).re) x = extDeriv (imaginaryPotentialZeroForm g) x := by
  let L := fderiv ℂ g x
  have hL : HasFDerivAt g (L.restrictScalars ℝ) x :=
    h.hasFDerivAt.restrictScalars ℝ
  have hRe : fderiv ℝ (fun y => (g y).re) x = Complex.reCLM.comp (L.restrictScalars ℝ) :=
    (Complex.reCLM.hasFDerivAt.comp x hL).fderiv
  have hIm : fderiv ℝ (fun y => (g y).im) x = Complex.imCLM.comp (L.restrictScalars ℝ) :=
    (Complex.imCLM.hasFDerivAt.comp x hL).fderiv
  unfold complexPotentialOneForm imaginaryPotentialZeroForm
  rw [extDeriv_constOfIsEmpty, hRe, hIm]
  congr 1
  ext v
  change -(L (Complex.I • v)).re = (L v).im
  rw [map_smul]
  simp [Complex.mul_re, smul_eq_mul]

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exterior derivative of the conjugate differential of a
locally holomorphic real potential is zero. -/
theorem extDeriv_complexPotentialOneForm_real_part_eq_zero {g : E → ℂ} {x : E}
    (hHol : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y)
    (hIm : ContDiffAt ℝ (minSmoothness ℝ 2) (fun y => (g y).im) x) :
    extDeriv (complexPotentialOneForm (fun y => (g y).re)) x = 0 := by
  have hNear : complexPotentialOneForm (fun y => (g y).re) =ᶠ[𝓝 x]
      extDeriv (imaginaryPotentialZeroForm g) :=
    hHol.mono fun _ hy => complexPotentialOneForm_real_part_eq_exact hy
  rw [hNear.extDeriv_eq]
  apply extDeriv_extDeriv_apply _ le_rfl
  let c := constOfIsEmptyLIE ℝ E ℝ (Fin 0)
  exact c.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hIm

set_option maxHeartbeats 9600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The real curvature term contributed by the squared norm of a
nonzero holomorphic change of frame vanishes. -/
theorem extDeriv_complexPotentialOneForm_log_normSq_eq_zero {g : E → ℂ} {x : E}
    (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (Complex.normSq (g y)))) x = 0 := by
  let q (y : E) := g y / g x
  have hQ : AnalyticAt ℂ q x := hg.div_const
  have hQ₀ : q x ∈ slitPlane := by
    change g x / g x ∈ slitPlane
    rw [div_self h₀]
    exact one_mem_slitPlane
  let l (y : E) := Complex.log (q y) + Complex.log (g x)
  have hL : AnalyticAt ℂ l x := (hQ.clog hQ₀).add analyticAt_const
  let b (y : E) : ℂ := 2 * l y
  have hB : AnalyticAt ℂ b x := analyticAt_const.mul hL
  have hNear : ∀ᶠ y in 𝓝 x, q y ∈ slitPlane :=
    hQ.continuousAt.eventually (isOpen_slitPlane.eventually_mem hQ₀)
  have hEq : (fun y => Real.log (Complex.normSq (g y))) =ᶠ[𝓝 x] fun y => (b y).re := by
    filter_upwards [hNear] with y hy
    have hExp : Complex.exp (l y) = g y := by
      change Complex.exp (Complex.log (q y) + Complex.log (g x)) = _
      rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hy), Complex.exp_log h₀]
      exact div_mul_cancel₀ _ h₀
    rw [← hExp, Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add, Real.log_exp]
    simp [b, Complex.mul_re, two_mul]
  have hDeriv : fderiv ℝ (fun y => Real.log (Complex.normSq (g y))) =ᶠ[𝓝 x]
      fderiv ℝ (fun y => (b y).re) := hEq.fderiv
  have hForm : complexPotentialOneForm (fun y => Real.log (Complex.normSq (g y))) =ᶠ[𝓝 x]
      complexPotentialOneForm (fun y => (b y).re) := by
    filter_upwards [hDeriv] with y hy
    simp only [complexPotentialOneForm, hy]
  rw [hForm.extDeriv_eq]
  apply extDeriv_complexPotentialOneForm_real_part_eq_zero (g := b) (x := x)
    (hB.eventually_analyticAt.mono fun _ hy => hy.differentiableAt)
  have hDiff : ContDiffAt ℂ (minSmoothness ℝ 2) b x := hB.contDiffAt
  exact Complex.imCLM.contDiff.contDiffAt.comp x (hDiff.restrict_scalars ℝ)

end

end Uniruledness.AbelianCover

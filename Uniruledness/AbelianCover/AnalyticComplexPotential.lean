import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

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
  rw [complexPotentialOneForm, imaginaryPotentialZeroForm, extDeriv_constOfIsEmpty, hRe, hIm]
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

end

end Uniruledness.AbelianCover

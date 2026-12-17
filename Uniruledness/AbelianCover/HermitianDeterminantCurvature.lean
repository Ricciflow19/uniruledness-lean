import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Uniruledness.AbelianCover.AnalyticComplexPotential

/-!
# Local curvature of a Hermitian metric determinant
-/

namespace Uniruledness.AbelianCover

open Complex Matrix
open Filter
open scoped BigOperators Matrix Topology

noncomputable section

variable {I E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

/-- The real determinant density changes by the squared modulus of
the frame determinant. -/
theorem hermitianDeterminantDensity_change (H A : Matrix I I ℂ) :
    (Aᴴ * H * A).det.re = H.det.re * Complex.normSq A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have h : star A.det * A.det = (Complex.normSq A.det : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.normSq] <;> ring
  rw [mul_assoc, mul_comm H.det A.det, ← mul_assoc, h]
  simp [Complex.mul_re, mul_comm]

private theorem analyticAt_matrix_det {A : E → Matrix I I ℂ} {x : E}
    (h : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) : AnalyticAt ℂ (fun y => (A y).det) x := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => h (σ i) i))

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant potential gives the same curvature form in
every pair of local frames related by a holomorphic invertible
matrix. -/
theorem hermitianDeterminantCurvature_change
    {H A : E → Matrix I I ℂ} {x : E}
    (hH : ContDiffAt ℝ 2 (fun y => (H y).det.re) x) (hH₀ : 0 < (H x).det.re)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) (hA₀ : (A x).det ≠ 0) :
    extDeriv (complexPotentialOneForm (fun y => Real.log ((A y)ᴴ * H y * A y).det.re)) x =
      extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x := by
  simp_rw [hermitianDeterminantDensity_change]
  exact hermitianCurvature_eq_of_holomorphic_frame_change hH hH₀ (analyticAt_matrix_det hA) hA₀

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a holomorphic change of chart, the curvature formed from the
metric determinant is the pullback of the curvature on the target.
The determinant of the change of frame contributes no curvature. -/
theorem hermitianDeterminantCurvature_holomorphic_chart_change
    {H A : E → Matrix I I ℂ} {G : F → Matrix I I ℂ} {u : E → F} {x : E}
    (hu : AnalyticAt ℂ u x)
    (hG : ContDiffAt ℝ 2 (fun y => (G y).det.re) (u x)) (hG₀ : 0 < (G (u x)).det.re)
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x) (hA₀ : (A x).det ≠ 0)
    (hEq : ∀ᶠ y in 𝓝 x, H y = (A y)ᴴ * G (u y) * A y) :
    extDeriv (complexPotentialOneForm (fun y => Real.log (H y).det.re)) x =
      ContinuousAlternatingMap.compContinuousLinearMap
        (extDeriv (complexPotentialOneForm (fun y => Real.log (G y).det.re)) (u x))
        (fderiv ℝ u x) := by
  have hPot : (fun y => Real.log (H y).det.re) =ᶠ[𝓝 x]
      (fun y => Real.log ((A y)ᴴ * G (u y) * A y).det.re) :=
    hEq.mono fun _ hy => congrArg (fun M : Matrix I I ℂ => Real.log M.det.re) hy
  have hDeriv := hPot.fderiv (𝕜 := ℝ)
  have hForms : complexPotentialOneForm (fun y => Real.log (H y).det.re) =ᶠ[𝓝 x]
      complexPotentialOneForm (fun y => Real.log ((A y)ᴴ * G (u y) * A y).det.re) := by
    filter_upwards [hDeriv] with y hy
    simp only [complexPotentialOneForm, hy]
  rw [hForms.extDeriv_eq]
  have huR : ContDiffAt ℝ 2 u x := hu.contDiffAt.restrict_scalars ℝ
  have hComp : ContDiffAt ℝ 2 (fun y => (G (u y)).det.re) x := hG.comp x huR
  rw [hermitianDeterminantCurvature_change (H := fun y => G (u y)) hComp hG₀ hA hA₀]
  exact extDeriv_complexPotentialOneForm_comp_of_holomorphic (hG.log hG₀.ne') hu

end

end Uniruledness.AbelianCover

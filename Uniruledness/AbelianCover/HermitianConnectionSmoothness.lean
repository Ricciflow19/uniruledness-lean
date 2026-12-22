import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Operator.Bilinear
import Uniruledness.AbelianCover.ComplexMatrixDifferential
import Uniruledness.AbelianCover.KahlerCoordinateCurvature

/-!
# Regularity of the Hermitian connection
-/

namespace Uniruledness.AbelianCover

open Filter Matrix
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

local notation "V" => I → ℂ
local notation "Mat" => Matrix I I ℂ

private theorem matrixDet_differentiableAt {H : V → Mat} {x : V}
    (h : ∀ i j, DifferentiableAt ℝ (fun y => H y i j) x) :
    DifferentiableAt ℝ (fun y => (H y).det) x := by
  simp_rw [Matrix.det_apply']
  fun_prop

private theorem matrixInv_differentiableAt {H : V → Mat} {x : V}
    (h : DifferentiableAt ℝ H x) (hInv : ∀ᶠ z in 𝓝 x, IsUnit (H z).det) :
    DifferentiableAt ℝ (fun y => (H y)⁻¹) x := by
  have hEntries (i j : I) : DifferentiableAt ℝ (fun y => H y i j) x :=
    matrixEntry_differentiableAt i j h
  have hDet := matrixDet_differentiableAt hEntries
  have hAdj : DifferentiableAt ℝ (fun y => (H y).adjugate) x := by
    change DifferentiableAt ℝ (fun y i j => (H y).adjugate i j) x
    apply differentiableAt_pi.mpr
    intro i
    apply differentiableAt_pi.mpr
    intro j
    simp_rw [Matrix.adjugate_apply]
    apply matrixDet_differentiableAt
    intro a b
    by_cases ha : a = j
    · subst a
      simp [Matrix.updateRow_apply]
    · simpa [Matrix.updateRow_apply, ha] using hEntries a b
  have hEq : (fun y => (H y)⁻¹) =ᶠ[𝓝 x] fun y => ((H y).det)⁻¹ • (H y).adjugate := by
    filter_upwards [hInv] with z hz
    rw [Matrix.nonsing_inv_apply _ hz, Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  exact ((hDet.inv hInv.self_of_nhds.ne_zero).smul hAdj).congr_of_eventuallyEq hEq

set_option backward.isDefEq.respectTransparency false in
private theorem hermitianMatrixPartial_differentiableAt (H : V → Mat) (x u : V)
    (hH : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z) :
    DifferentiableAt ℝ (fun z => hermitianMatrixPartial H z u) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ H) x :=
    (hH.self_of_nhds.fderiv_right (by norm_num)).differentiableAt_one
  have hEval (w : V) : DifferentiableAt ℝ (fun z => fderiv ℝ H z w) x := by
    let L : (V →L[ℝ] Mat) →L[ℝ] Mat := ContinuousLinearMap.apply ℝ Mat w
    have h : DifferentiableAt ℝ (L : (V →L[ℝ] Mat) → Mat) (fderiv ℝ H x) := L.differentiableAt
    exact h.comp x hD
  have hEq : (fun z => hermitianMatrixPartial H z u) =ᶠ[𝓝 x]
      fun z => (2 : ℂ)⁻¹ • (fderiv ℝ H z u - Complex.I • fderiv ℝ H z (Complex.I • u)) := by
    filter_upwards [hH] with z hz
    have he (w : V) : hermitianDerivativeMatrix H z w = fderiv ℝ H z w := by
      ext i j
      exact matrixFDeriv_entry_apply i j (hz.differentiableAt (by norm_num))
    rw [hermitianMatrixPartial, he, he]
  exact (((hEval u).sub ((hEval (Complex.I • u)).const_smul Complex.I)).const_smul
    ((2 : ℂ)⁻¹)).congr_of_eventuallyEq hEq

/-- A twice continuously differentiable, locally nondegenerate
Hermitian matrix has a differentiable connection matrix. -/
theorem kahlerCoordinateMatrixConnection_differentiableAt (H : V → Mat) (x u : V)
    (hH : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 H z)
    (hInv : ∀ᶠ z in 𝓝 x, IsUnit (H z).det) :
    DifferentiableAt ℝ (fun z => kahlerCoordinateMatrixConnection H z u) x :=
  matrixDifferentiableAt_mul (matrixInv_differentiableAt (hH.self_of_nhds.differentiableAt (by norm_num)) hInv)
    (hermitianMatrixPartial_differentiableAt H x u hH)

end

end Uniruledness.AbelianCover
